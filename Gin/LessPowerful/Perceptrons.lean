module

public import Gin.Powerful.Mlp

/-! # Section 5.1: perceptrons with one layer -/

@[expose] public section

namespace Gin

open Finset Matrix

theorem mulVec_sumPool {𝒳 : Type*} {n l : ℕ} (W : Matrix (Fin l) (Fin n) ℝ) (f : 𝒳 → Fin n → ℝ)
    (X : Multiset 𝒳) : W *ᵥ sumPool f X = sumPool (fun x => W *ᵥ f x) X := by
  induction X using Multiset.induction_on with
  | empty => simp [sumPool]
  | cons x X ih =>
    simp only [sumPool, Multiset.map_cons, Multiset.sum_cons, mulVec_add] at ih ⊢
    rw [ih]

/-- ReLU is homogeneous. -/
theorem relu_smul {ι : Type*} {t : ℝ} (ht : 0 ≤ t) (y : ι → ℝ) : relu (t • y) = t • relu y := by
  ext i
  simp only [relu, Pi.smul_apply, smul_eq_mul, mul_max_of_nonneg _ _ ht, mul_zero]

/-- The step of the proof of Lemma 7: on positive multiples of one vector, the coordinates of `W x` have the
same sign, so that `∑ x ∈ X, ReLU(W x) = ReLU(W ∑ x ∈ X, x)`. -/
theorem sumPool_relu_mulVec {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (y : Fin m → ℝ)
    {X : Multiset ℝ} (hX : ∀ t ∈ X, 0 < t) :
    sumPool (fun x => relu (W *ᵥ x)) (X.map (· • y)) = relu (W *ᵥ (X.sum • y)) := by
  have hs : 0 ≤ X.sum := Multiset.sum_nonneg fun t ht => (hX t ht).le
  ext i
  rw [sumPool_apply, Multiset.map_map, relu, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hW : ∀ t : ℝ, relu (W *ᵥ (t • y)) i = max 0 (t * (W *ᵥ y) i) := fun t => by
    rw [relu, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rcases le_or_gt ((W *ᵥ y) i) 0 with h | h
  · -- The coordinate is not positive at any `x`, and both sides are `0`.
    rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hs h)]
    refine Multiset.sum_eq_zero fun r hr => ?_
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hr
    exact (hW t).trans (max_eq_left (mul_nonpos_of_nonneg_of_nonpos (hX t ht).le h))
  · -- The coordinate is positive at every `x`, and ReLU is linear.
    rw [max_eq_right (mul_nonneg hs h.le)]
    refine Eq.trans (congrArg Multiset.sum (Multiset.map_congr rfl fun t ht => (hW t).trans
      (max_eq_right (mul_nonneg (hX t ht).le h.le)))) ?_
    exact (Multiset.sum_map_mul_right (f := fun t => t)).trans (by rw [Multiset.map_id'])

/-- **Lemma 7** (`theorem:mlp`). There are two different finite multisets `X₁` and `X₂` such that
`∑ x ∈ X₁, ReLU(W x) = ∑ x ∈ X₂, ReLU(W x)` for every linear map `W`. They are the paper's
`{1, 1, 1, 1, 1}` and `{2, 3}`, as multiples of the vector of ones, and their elements are positive. -/
theorem lemma7 (m : ℕ) : ∃ X₁ X₂ : Multiset (Fin m → ℝ), X₁ ≠ X₂ ∧ (∀ x ∈ X₁ + X₂, ∀ i, 0 < x i) ∧
    ∀ (n : ℕ) (W : Matrix (Fin n) (Fin m) ℝ),
      sumPool (fun x => relu (W *ᵥ x)) X₁ = sumPool (fun x => relu (W *ᵥ x)) X₂ := by
  let X₁ : Multiset ℝ := Multiset.replicate 5 1
  let X₂ : Multiset ℝ := {2, 3}
  have h₁ : ∀ t ∈ X₁, 0 < t := fun t ht => by rw [Multiset.eq_of_mem_replicate ht]; exact one_pos
  have h₂ : ∀ t ∈ X₂, 0 < t := fun t ht => by
    simp only [X₂, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> norm_num
  refine ⟨X₁.map (· • (1 : Fin m → ℝ)), X₂.map (· • (1 : Fin m → ℝ)), fun h => ?_,
    fun x hx i => ?_, fun n W => ?_⟩
  · have := congrArg Multiset.card h
    simp [X₁, X₂] at this
  · rw [← Multiset.map_add] at hx
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
    rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact (Multiset.mem_add.mp ht).elim (h₁ t) (h₂ t)
  · rw [sumPool_relu_mulVec W 1 h₁, sumPool_relu_mulVec W 1 h₂]
    congr 3
    simp only [X₁, X₂, Multiset.sum_replicate, Multiset.insert_eq_cons, Multiset.sum_cons,
      Multiset.sum_singleton]
    norm_num

/-! ### Graphs that perceptrons with one layer do not distinguish -/

/-- A path with four nodes, `4, 5, 6, 7`, whose two ends have two leaves each. -/
def broom : SimpleGraph (Fin 8) := SimpleGraph.fromRel fun i j =>
  (i, j) ∈ ([(0, 4), (1, 4), (4, 5), (5, 6), (6, 7), (2, 7), (3, 7)] : List (Fin 8 × Fin 8))

/-- A star with four leaves, with the center `4`, and a triangle, `5, 6, 7`. -/
def starTriangle : SimpleGraph (Fin 8) := SimpleGraph.fromRel fun i j =>
  (i, j) ∈ ([(0, 4), (1, 4), (2, 4), (3, 4), (5, 6), (6, 7), (5, 7)] : List (Fin 8 × Fin 8))

instance : DecidableRel broom.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
instance : DecidableRel starTriangle.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The factors of the features: `1` at the leaves and `2` at the other nodes. In both graphs, the sum
over the neighbors of a node is twice the factor of the node. -/
def factor : Fin 8 → ℕ := ![1, 1, 1, 1, 2, 2, 2, 2]

/-- When the sum of the factors over the neighbors of each node is twice its factor, the features stay the
multiples of one vector by the factors, since ReLU is homogeneous. -/
theorem feature_factor {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (hG : ∀ v, ∑ u with G.Adj v u, factor u = 2 * factor v) {d : ℕ → ℕ} (ε : ℕ → ℝ)
    (W : ∀ k, Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ) (y : Fin (d 0) → ℝ) (k : ℕ) (v : Fin 8) :
    (gin ε fun k x => relu (W k *ᵥ x)).feature G (fun v => (factor v : ℝ) • y) k v =
      (factor v : ℝ) • (Nat.rec (motive := fun k => Fin (d k) → ℝ) y
        (fun k z => relu (W k *ᵥ ((3 + ε k) • z))) k) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    change relu (W k *ᵥ ((1 + ε k) • _ + (nbhd G _ v).sum)) = _
    rw [sum_nbhd]
    simp only [ih]
    rw [← Finset.sum_smul, ← Nat.cast_sum, hG v, smul_smul, ← add_smul,
      show (1 + ε k) * (factor v : ℝ) + ((2 * factor v : ℕ) : ℝ) = factor v * (3 + ε k) by
        push_cast; ring,
      ← smul_smul, mulVec_smul, relu_smul (Nat.cast_nonneg _)]

/-- **Section 5, less powerful than the test** (`gin:perceptron-less-powerful`). There are two graphs,
whose nodes have the features `y` and `2 y`, that the Weisfeiler–Lehman test tells apart at the first
iteration when `y ≠ 0`, and that no network with perceptrons with one layer and no bias in the place of the
multi-layer perceptrons of GIN tells apart, whatever `ε`, the weights, the number of layers and the
readout. The paper shows the loss for multisets, in Lemma 7. -/
theorem perceptron_less_powerful : ∃ (V : Type) (_ : Fintype V) (G₁ G₂ : SimpleGraph V) (t : V → ℕ),
    (∀ v, t v = 1 ∨ t v = 2) ∧
    (∀ {m : ℕ} (y : Fin m → ℝ), y ≠ 0 → ∀ T : WLTest (Fin m → ℝ),
      T.DecidesAt 1 G₁ (fun v => (t v : ℝ) • y) G₂ fun v => (t v : ℝ) • y) ∧
    ∀ {d : ℕ → ℕ} (ε : ℕ → ℝ) (W : ∀ k, Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ) (y : Fin (d 0) → ℝ)
      (K : ℕ), nodes ((gin ε fun k x => relu (W k *ᵥ x)).feature G₁ (fun v => (t v : ℝ) • y) K) =
        nodes ((gin ε fun k x => relu (W k *ᵥ x)).feature G₂ (fun v => (t v : ℝ) • y) K) := by
  refine ⟨Fin 8, inferInstance, broom, starTriangle, factor, by decide, fun y hy T hT => ?_,
    fun ε W y K => ?_⟩
  · have h1 : T.label starTriangle (fun v => (factor v : ℝ) • y) 1 4 ∈
        nodes (T.label broom (fun v => (factor v : ℝ) • y) 1) := hT ▸ mem_nodes.mpr ⟨4, rfl⟩
    obtain ⟨u, hu⟩ := mem_nodes.mp h1
    have h2 : nbhd broom (fun v => T.init ((factor v : ℝ) • y)) u =
      nbhd starTriangle (fun v => T.init ((factor v : ℝ) • y)) 4 := (Prod.mk.inj
        (T.hash_injective 0 hu)).2
    have h3 : nbhd broom factor u = nbhd starTriangle factor 4 := nbhd_eq_nbhd (fun a b hab =>
      Nat.cast_injective (R := ℝ) (smul_left_injective ℝ hy (T.init_injective hab))) h2
    rw [nbhd_eq, nbhd_eq] at h3
    have h4 : ∀ u, ({w | broom.Adj u w} : Finset (Fin 8)).val.map factor ≠
        ({w | starTriangle.Adj 4 w} : Finset (Fin 8)).val.map factor := by decide
    exact h4 u h3
  · refine congrArg nodes (funext fun v => ?_)
    rw [feature_factor (by decide), feature_factor (by decide)]

/-- **Section 5.1, the bias** (`gin:bias`). On a finite set of vectors, with a bias and enough outputs, the
sum of a perceptron with one layer is different for each multiset, of any size. -/
theorem exists_perceptron_injOn {m : ℕ} {S : Set (Fin m → ℝ)} (hS : S.Finite) :
    ∃ (n : ℕ) (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ),
      Set.InjOn (sumPool fun x => relu (W *ᵥ x + b)) {X | ∀ x ∈ X, x ∈ S} := by
  classical
  have := hS.fintype
  let e := Fintype.equivFin S
  -- The one-hot encodings of the elements of `S`, as combinations of the outputs.
  let g : (Fin m → ℝ) → Fin (Fintype.card S) → ℝ :=
    fun x => if h : x ∈ S then oneHot (e ⟨x, h⟩) else 0
  obtain ⟨n, W, b, W₂, h⟩ := exists_relu_interpolation hS g
  refine ⟨n, W, b, fun X hX Y hY hXY => ?_⟩
  have h1 : ∀ Z : Multiset (Fin m → ℝ), (hZ : ∀ x ∈ Z, x ∈ S) →
      W₂ *ᵥ sumPool (fun x => relu (W *ᵥ x + b)) Z =
        sumPool oneHot (Z.attach.map fun a => e ⟨a.1, hZ a.1 a.2⟩) := fun Z hZ => by
    rw [mulVec_sumPool, sumPool_congr fun x hx => h x (hZ x hx), sumPool_map]
    conv_lhs => rw [← Z.attach_map_val, sumPool_map]
    exact sumPool_congr fun a _ => dite_eq_left (hZ a.1 a.2)
  have h2 := sumPool_oneHot_injective
    ((h1 X hX).symm.trans ((congrArg (W₂ *ᵥ ·) hXY).trans (h1 Y hY)))
  have h3 := congrArg (Multiset.map fun j => ((e.symm j : S) : Fin m → ℝ)) h2
  simpa [Multiset.map_map, Function.comp_def] using h3

/-- **Section 5.1, not a universal approximator** (`gin:not-universal`). The sum of a perceptron with one
layer and a bias, followed by an affine map, or by another perceptron with one layer, does not approximate
the function of multisets that is `1` on the multisets with two elements and `0` on the others: on one to
three copies of any vector `y`, the error is at least `1/2`. -/
theorem perceptron_not_universal {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ)
    (u : Fin n → ℝ) (c : ℝ) (y : Fin m → ℝ) :
    let h : Multiset (Fin m → ℝ) → ℝ := fun X => u ⬝ᵥ sumPool (fun x => relu (W *ᵥ x + b)) X + c
    let g : Multiset (Fin m → ℝ) → ℝ := fun X => if X.card = 2 then 1 else 0
    (∃ j ∈ Icc 1 3, 1 / 2 ≤ |h (Multiset.replicate j y) - g (Multiset.replicate j y)|) ∧
      ∃ j ∈ Icc 1 3, 1 / 2 ≤ |max 0 (h (Multiset.replicate j y)) - g (Multiset.replicate j y)| := by
  intro h g
  let r := u ⬝ᵥ relu (W *ᵥ y + b)
  have hh : ∀ j : ℕ, h (Multiset.replicate j y) = j * r + c := fun j => by
    simp only [h, r, sumPool, Multiset.map_replicate, Multiset.sum_replicate]
    rw [← Nat.cast_smul_eq_nsmul ℝ, dotProduct_smul, smul_eq_mul]
  have hg : ∀ j : ℕ, g (Multiset.replicate j y) = if j = 2 then 1 else 0 := fun j => by
    simp only [g, Multiset.card_replicate]
  -- An error less than `1/2` at the three multisets contradicts convexity.
  have key : ∀ F : ℝ → ℝ, 2 * F (2 * r + c) ≤ F (1 * r + c) + F (3 * r + c) →
      ∃ j ∈ Icc 1 3, 1 / 2 ≤ |F (h (Multiset.replicate j y)) - g (Multiset.replicate j y)| := by
    intro F hF
    by_contra! hlt
    have h1 := (abs_lt.mp (hlt 1 (by decide))).2
    have h2 := (abs_lt.mp (hlt 2 (by decide))).1
    have h3 := (abs_lt.mp (hlt 3 (by decide))).2
    rw [hh, hg] at h1 h2 h3
    push_cast at h1 h2 h3
    linarith
  refine ⟨key id (by simp only [id]; linarith), key (max 0) ?_⟩
  have h4 : max 0 (2 * r + c) ≤ (max 0 (1 * r + c) + max 0 (3 * r + c)) / 2 := by
    refine max_le ?_ ?_
    · linarith [le_max_left 0 (1 * r + c), le_max_left 0 (3 * r + c)]
    · linarith [le_max_right 0 (1 * r + c), le_max_right 0 (3 * r + c)]
  linarith

end Gin
