module

public import Gin.LessPowerful.Structures
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-! # Section 5.2: node degrees as input features -/

@[expose] public section

namespace Gin

open Finset

universe v

variable {H : ℕ → Type} {m : ℕ → Type}

/-- The networks that aggregate by the sum of `f`, with any function to combine. -/
def sumGNN (f : ∀ k, H k → m k → ℝ) (φ : ∀ k, H k → (m k → ℝ) → H (k + 1)) : GNN H where
  A k := m k → ℝ
  aggregate k := sumPool (f k)
  combine := φ

/-- **Section 5.2, the mean recovers the sum** (`gin:degree-mean`). When the input feature of each node
gives its degree, as `δ (x v)`, a network that aggregates by means computes the features of any network
that aggregates by sums: it keeps the degree, and multiplies the mean by it. -/
theorem mean_recovers_sum (f : ∀ k, H k → m k → ℝ) (φ : ∀ k, H k → (m k → ℝ) → H (k + 1))
    (δ : H 0 → ℕ) {V : Type v} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → H 0)
    (hx : ∀ v, δ (x v) = G.degree v) (k : ℕ) (v : V) :
    (meanGNN (H := fun k => ℕ × H k) (fun k h => f k h.2)
        fun k h a => (h.1, φ k h.2 ((h.1 : ℝ) • a))).feature G (fun v => (δ (x v), x v)) k v =
      (δ (x v), (sumGNN f φ).feature G x k v) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    have h1 := funext ih
    have hcard : (nbhd G ((sumGNN f φ).feature G x k) v).card = G.degree v := by
      rw [nbhd_eq, Multiset.card_map, card_val, ← G.card_neighborFinset_eq_degree,
        G.neighborFinset_eq_filter]
    -- The degree times the mean is the sum.
    have h2 : (δ (x v) : ℝ) • meanPool (fun h : ℕ × H k => f k h.2)
        (nbhd G (fun v => (δ (x v), (sumGNN f φ).feature G x k v)) v) =
          sumPool (f k) (nbhd G ((sumGNN f φ).feature G x k) v) := by
      have h3 : sumPool (fun h : ℕ × H k => f k h.2)
          (nbhd G (fun v => (δ (x v), (sumGNN f φ).feature G x k v)) v) =
            sumPool (f k) (nbhd G ((sumGNN f φ).feature G x k) v) := by
        rw [nbhd_eq, nbhd_eq, sumPool_map, sumPool_map]
      have h4 : (nbhd G (fun v => (δ (x v), (sumGNN f φ).feature G x k v)) v).card = G.degree v := by
        rw [← hcard, nbhd_eq, nbhd_eq, Multiset.card_map, Multiset.card_map]
      rw [meanPool, h3, h4, hx, smul_smul]
      by_cases h0 : G.degree v = 0
      · rw [h0] at hcard
        rw [Multiset.card_eq_zero.mp hcard]
        simp [sumPool]
      · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h0), one_smul]
    simp only [GNN.feature, h1]
    exact Prod.ext rfl (congrArg (φ k _) h2)

/-- A tree with seven nodes: the node `0` between the nodes `1` and `2`, which have two leaves each. -/
def degreeTree : SimpleGraph (Fin 7) := SimpleGraph.fromRel fun i j =>
  (i, j) ∈ ([(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6)] : List (Fin 7 × Fin 7))

/-- A cycle with four nodes, two of which, `2` and `3`, not adjacent, have a leaf each. -/
def degreeCycle : SimpleGraph (Fin 6) := SimpleGraph.fromRel fun i j =>
  (i, j) ∈ ([(0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 5)] : List (Fin 6 × Fin 6))

instance : DecidableRel degreeTree.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidableRel degreeCycle.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- **Section 5.2, the maximum does not recover the sum** (`gin:degree-max`). With the degrees as input
features, a network that aggregates by maxima gives the same feature, after any number of layers, to two
nodes whose neighbors have the degrees `1, 1, 2` and `1, 2, 2`, with the sums `4` and `5`. -/
theorem max_not_recovers_sum (f : ∀ k, H k → m k → ℝ) (φ : ∀ k, H k → (m k → ℝ) → H (k + 1))
    (y : ℕ → H 0) (k : ℕ) :
    (maxGNN f φ).feature degreeTree (fun v => y (degreeTree.degree v)) k 1 =
      (maxGNN f φ).feature degreeCycle (fun v => y (degreeCycle.degree v)) k 2 ∧
    (nbhd degreeTree (fun v => degreeTree.degree v) 1).sum = 4 ∧
    (nbhd degreeCycle (fun v => degreeCycle.degree v) 2).sum = 5 := by
  -- The degrees of the neighbors of a node with this degree, without the multiplicities.
  let D : ℕ → Multiset ℕ := fun d => if d = 3 then {1, 2} else {3}
  have h₁ : ∀ v a, a ∈ nbhd degreeTree (fun v => degreeTree.degree v) v ↔
      a ∈ D (degreeTree.degree v) := fun v a => by
    rw [nbhd_eq, ← Multiset.mem_toFinset, ← Multiset.mem_toFinset (s := D _)]
    have : ∀ v, (({u | degreeTree.Adj v u} : Finset _).val.map fun v => degreeTree.degree v).toFinset =
      (D (degreeTree.degree v)).toFinset := by decide
    rw [this v]
  have h₂ : ∀ v a, a ∈ nbhd degreeCycle (fun v => degreeCycle.degree v) v ↔
      a ∈ D (degreeCycle.degree v) := fun v a => by
    rw [nbhd_eq, ← Multiset.mem_toFinset, ← Multiset.mem_toFinset (s := D _)]
    have : ∀ v, (({u | degreeCycle.Adj v u} : Finset _).val.map fun v => degreeCycle.degree v).toFinset =
      (D (degreeCycle.degree v)).toFinset := by decide
    rw [this v]
  refine ⟨(maxGNN_feature f φ y h₁ k 1).trans (maxGNN_feature f φ y h₂ k 2).symm, ?_, ?_⟩
  · rw [nbhd_eq]; decide
  · rw [nbhd_eq]; decide

end Gin
