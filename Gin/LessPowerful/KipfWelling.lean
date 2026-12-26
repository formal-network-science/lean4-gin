module

public import Gcn.Defs
public import Gin.LessPowerful.Structures

/-! # Sections 2 and 5.2: the propagation rule of Kipf and Welling

Equation (2.3) of the paper takes the mean over the closed neighborhood, `D̃⁻¹ Ã`. The propagation rule of
Kipf and Welling (2017) is `D̃^(-1/2) Ã D̃^(-1/2)`, as `Gcn.gcn` states it in the formalization of their
paper. The two agree on every graph whose adjacent nodes have equal degrees, and on the star with two
leaves they differ. -/

@[expose] public section

namespace Gin

open Finset Matrix

universe v

variable {V : Type v} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem degree_adjMatrix_add_one (v : V) : Gcn.degree (G.adjMatrix ℝ + 1) v = G.degree v + 1 := by
  simp only [Gcn.degree, Matrix.add_apply, sum_add_distrib]
  congr 1
  · simp only [SimpleGraph.adjMatrix_apply, sum_boole]
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  · simp only [Matrix.one_apply, sum_ite_eq, mem_univ, ite_true]

theorem renormAdj_apply (u v : V) : Gcn.renormAdj (G.adjMatrix ℝ) u v =
    (√(G.degree u + 1))⁻¹ * (G.adjMatrix ℝ + 1) u v * (√(G.degree v + 1))⁻¹ := by
  simp only [Gcn.renormAdj, Gcn.normAdj, mul_diagonal, diagonal_mul, degree_adjMatrix_add_one]

/-- **Section 2, the mean of graph convolutional networks** (`gin:gcn-regular`). When adjacent nodes have
equal degrees, that is, when every connected component is regular, Equation (2.3) is the propagation rule
of Kipf and Welling, for every input and any number of layers. -/
theorem gcn_eq_gcnFeature (hG : ∀ u v, G.Adj u v → G.degree u = G.degree v) {d : ℕ → ℕ}
    (W : ∀ k, Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ) (x : V → Fin (d 0) → ℝ) (k : ℕ) (v : V) :
    Gcn.gcn (F := fun k => Fin (d k)) (fun _ => Gcn.relu) (G.adjMatrix ℝ) (fun l => (W l)ᵀ)
      (Matrix.of x) k v = gcnFeature W G x k v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    let h := gcnFeature W G x k
    have hr : (0 : ℝ) ≤ G.degree v + 1 := by positivity
    -- The entry of a neighbor, or of `v` itself, has the degree of `v` twice, and the others are zero.
    have hrow : ∀ u, Gcn.renormAdj (G.adjMatrix ℝ) v u =
        ((G.degree v : ℝ) + 1)⁻¹ * (G.adjMatrix ℝ + 1) v u := fun u => by
      rw [renormAdj_apply]
      by_cases huv : v = u ∨ G.Adj v u
      · have hd : G.degree u = G.degree v := huv.elim (fun h => h ▸ rfl) fun h => (hG v u h).symm
        rw [hd, mul_right_comm, ← mul_inv, Real.mul_self_sqrt hr]
      · have h0 : (G.adjMatrix ℝ + 1) v u = 0 := by
          rw [Matrix.add_apply, SimpleGraph.adjMatrix_apply, Matrix.one_apply,
            ite_eq_right fun h => huv (.inr h), ite_eq_right fun h => huv (.inl h), add_zero]
        rw [h0, mul_zero, zero_mul, mul_zero]
    have hcard : (nbhd G h v).card = G.degree v := by
      rw [nbhd_eq, Multiset.card_map, card_val, ← G.card_neighborFinset_eq_degree,
        G.neighborFinset_eq_filter]
    -- The row of `v` in the product is the mean.
    have hmean : (Gcn.renormAdj (G.adjMatrix ℝ) * Matrix.of h) v = meanPool id (h v ::ₘ nbhd G h v) := by
      ext i
      rw [meanPool_apply, sumPool, Multiset.map_id, Multiset.sum_cons, sum_nbhd, Multiset.card_cons,
        hcard, Matrix.mul_apply]
      simp only [hrow, mul_assoc, ← mul_sum, Matrix.add_apply, add_mul, sum_add_distrib,
        Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true,
        SimpleGraph.adjMatrix_apply, of_apply,
        Pi.add_apply, Finset.sum_apply, sum_filter, ite_apply, Pi.zero_apply]
      push_cast
      ring
    have hih : Gcn.gcn (F := fun k => Fin (d k)) (fun _ => Gcn.relu) (G.adjMatrix ℝ) (fun l => (W l)ᵀ)
        (Matrix.of x) k = Matrix.of h := funext ih
    change Gcn.relu ((Gcn.renormAdj (G.adjMatrix ℝ) * Gcn.gcn (F := fun k => Fin (d k))
      (fun _ => Gcn.relu) (G.adjMatrix ℝ) (fun l => (W l)ᵀ) (Matrix.of x) k * (W k)ᵀ) v) =
        relu (W k *ᵥ meanPool id (h v ::ₘ nbhd G h v))
    rw [hih, ← hmean]
    have : (Gcn.renormAdj (G.adjMatrix ℝ) * Matrix.of h * (W k)ᵀ) v =
        W k *ᵥ (Gcn.renormAdj (G.adjMatrix ℝ) * Matrix.of h) v := by
      ext i
      simp only [Matrix.mul_apply, mulVec, dotProduct, transpose_apply, mul_comm]
    rw [this]
    rfl

/-- **Section 5.2, the propagation rule and the degrees** (`gin:gcn-degrees`). With one feature equal to
`1` on all the nodes, and the weight `1`, a layer of Kipf and Welling gives different features to the
center and to a leaf of the star with two leaves, while Equation (2.3) gives them the same. -/
theorem gcnLayer_star :
    Gcn.gcnLayer Gcn.relu ((star 2).adjMatrix ℝ) (Matrix.of fun _ (_ : Fin 1) => (1 : ℝ))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ≠
      Gcn.gcnLayer Gcn.relu ((star 2).adjMatrix ℝ) (Matrix.of fun _ (_ : Fin 1) => (1 : ℝ))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 ∧
    ∀ {d : ℕ → ℕ} (W : ∀ k, Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ) (a : Fin (d 0) → ℝ) (k : ℕ),
      gcnFeature W (star 2) (fun _ => a) k 0 = gcnFeature W (star 2) (fun _ => a) k 1 := by
  refine ⟨fun h => ?_, fun W a k => gcnFeature_unlabeled W a _ _ k 0 1⟩
  have hd0 : (star 2).degree 0 = 2 := by decide
  have hd1 : (star 2).degree 1 = 1 := by decide
  have hd2 : (star 2).degree 2 = 1 := by decide
  -- The output at a node is the sum of the entries of its row.
  have hout : ∀ v, Gcn.gcnLayer Gcn.relu ((star 2).adjMatrix ℝ) (Matrix.of fun _ (_ : Fin 1) => (1 : ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ) v 0 = max 0 (∑ u, Gcn.renormAdj ((star 2).adjMatrix ℝ) v u) :=
    fun v => by
      simp only [Gcn.gcnLayer, of_apply, Gcn.relu, Matrix.mul_one, Matrix.mul_apply, mul_one]
  have hpos : ∀ v u, 0 ≤ Gcn.renormAdj ((star 2).adjMatrix ℝ) v u := fun v u => by
    rw [renormAdj_apply, Matrix.add_apply, SimpleGraph.adjMatrix_apply, Matrix.one_apply]
    positivity
  have h1 := congrFun h 0
  rw [hout, hout, max_eq_right (sum_nonneg fun u _ => hpos 0 u),
    max_eq_right (sum_nonneg fun u _ => hpos 1 u)] at h1
  replace h1 := (Fin.sum_univ_three _).symm.trans (h1.trans (Fin.sum_univ_three _))
  simp only [renormAdj_apply, hd0, hd1, hd2, Matrix.add_apply, SimpleGraph.adjMatrix_apply,
    Matrix.one_apply] at h1
  rw [ite_eq_right (show ¬ (star 2).Adj 0 0 by decide), ite_eq_left (show (star 2).Adj 0 1 by decide),
    ite_eq_left (show (star 2).Adj 0 2 by decide), ite_eq_left (show (star 2).Adj 1 0 by decide),
    ite_eq_right (show ¬ (star 2).Adj 1 1 by decide), ite_eq_right (show ¬ (star 2).Adj 1 2 by decide)] at h1
  simp only [ite_true, show ((0 : Fin (2 + 1)) = 1) = False by decide,
    show ((0 : Fin (2 + 1)) = 2) = False by decide, show ((1 : Fin (2 + 1)) = 0) = False by decide,
    show ((1 : Fin (2 + 1)) = 2) = False by decide, ite_false] at h1
  push_cast at h1
  rw [show (2 : ℝ) + 1 = 3 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] at h1
  have h3 : (√3)⁻¹ * (√3)⁻¹ = (1 : ℝ) / 3 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h2 : (√2)⁻¹ * (√2)⁻¹ = (1 : ℝ) / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  -- `1/3 + 2 s t = s t + 1/2`, with `s = 1/√3` and `t = 1/√2`, gives `s t = 1/6`, but `(s t)² = 1/6`.
  have h4 : (√3)⁻¹ * (√2)⁻¹ = (1 : ℝ) / 6 := by linarith
  have h5 : ((√3)⁻¹ * (√2)⁻¹) * ((√3)⁻¹ * (√2)⁻¹) = (1 : ℝ) / 3 * (1 / 2) := by
    rw [mul_mul_mul_comm, h3, h2]
  rw [h4] at h5
  norm_num at h5

end Gin
