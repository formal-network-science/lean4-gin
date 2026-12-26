module

public import Gin.External.Hornik1989.Interpolation
public import Gin.Powerful.Sum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Section 4.1: the functions of the aggregator as multi-layer perceptrons -/

@[expose] public section

namespace Gin

open Finset Matrix

/-! ### Exact interpolation with ReLU -/

/-- The ramp `t ↦ ReLU(t) - ReLU(t - 1)`, a squashing function in the sense of Hornik, Stinchcombe and
White. -/
noncomputable def ramp (t : ℝ) : ℝ := max 0 t - max 0 (t - 1)

theorem ramp_of_nonpos {t : ℝ} (h : t ≤ 0) : ramp t = 0 := by
  rw [ramp, max_eq_left h, max_eq_left (by linarith), sub_zero]

theorem ramp_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ramp t = t := by
  rw [ramp, max_eq_right h0, max_eq_left (by linarith), sub_zero]

theorem ramp_of_one_le {t : ℝ} (h : 1 ≤ t) : ramp t = 1 := by
  rw [ramp, max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

theorem ramp_eq (t : ℝ) : ramp t = min 1 (max 0 t) := by
  rcases le_total t 0 with h | h
  · rw [ramp_of_nonpos h, max_eq_left h, min_eq_right zero_le_one]
  rcases le_total t 1 with h1 | h1
  · rw [ramp_of_mem h h1, max_eq_right h, min_eq_right h1]
  · rw [ramp_of_one_le h1, max_eq_right h, min_eq_left h1]

theorem isSquashing_ramp : External.Hornik1989.IsSquashing ramp where
  monotone s t h := by
    rw [ramp_eq, ramp_eq]
    exact min_le_min le_rfl (max_le_max le_rfl h)
  mem_Icc t := by
    rw [ramp_eq]
    exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  tendsto_atTop := tendsto_const_nhds.congr' (by
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht using (ramp_of_one_le ht).symm)
  tendsto_atBot := tendsto_const_nhds.congr' (by
    filter_upwards [Filter.eventually_le_atBot 0] with t ht using (ramp_of_nonpos ht).symm)

theorem dotProduct_eq_sum_append {N : ℕ} (u : Fin (N + N) → ℝ) (v : Fin (N + N) → ℝ) :
    u ⬝ᵥ v = ∑ j, u (Fin.castAdd N j) * v (Fin.castAdd N j) +
      ∑ j, u (Fin.natAdd N j) * v (Fin.natAdd N j) := Fin.sum_univ_add _

/-- On a finite set of vectors, a linear combination of rectified linear units takes any values: Theorem 2.5
of Hornik, Stinchcombe and White (1989), with two rectified units for each unit of the ramp. -/
theorem exists_relu_interpolation {m n : ℕ} {S : Set (Fin m → ℝ)} (hS : S.Finite)
    (g : (Fin m → ℝ) → Fin n → ℝ) : ∃ (l : ℕ) (W₁ : Matrix (Fin l) (Fin m) ℝ) (b₁ : Fin l → ℝ)
      (W₂ : Matrix (Fin n) (Fin l) ℝ), ∀ x ∈ S, W₂ *ᵥ relu (W₁ *ᵥ x + b₁) = g x := by
  obtain ⟨w, b, β, h⟩ := External.Hornik1989.theorem2_5 isSquashing_ramp ⟨0, ramp_of_nonpos le_rfl⟩
    ⟨1, ramp_of_one_le le_rfl⟩ hS.toFinset g
  let N := hS.toFinset.card
  refine ⟨N + N, Matrix.of (Fin.append w w), Fin.append b fun j => b j - 1,
    (Matrix.of (Fin.append β fun j => -β j))ᵀ, fun x hx => ?_⟩
  rw [← h x (hS.mem_toFinset.mpr hx)]
  ext i
  have h1 : ∀ j : Fin N, w j ⬝ᵥ x + (b j - 1) = w j ⬝ᵥ x + b j - 1 := fun j => by ring
  simp only [mulVec, transpose_apply, of_apply, dotProduct_eq_sum_append,
    Fin.append_left, Fin.append_right, relu, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Pi.neg_apply, ramp, h1]
  refine (Finset.sum_add_distrib (M := ℝ)).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  ring

/-- **Section 4.1, perceptrons on a finite set** (`gin:interpolation`). On a finite set of vectors, a
multi-layer perceptron with two layers takes any values. -/
theorem exists_isTwoLayerMLP_eqOn {m n : ℕ} {S : Set (Fin m → ℝ)} (hS : S.Finite)
    (g : (Fin m → ℝ) → Fin n → ℝ) : ∃ F, IsTwoLayerMLP F ∧ ∀ x ∈ S, F x = g x := by
  obtain ⟨l, W₁, b₁, W₂, h⟩ := exists_relu_interpolation hS g
  exact ⟨_, ⟨l, W₁, b₁, W₂, 0, rfl⟩, fun x hx => (add_zero _).trans (h x hx)⟩

/-! ### Perceptrons of any depth -/

theorem IsTwoLayerMLP.isMLP {m n : ℕ} {F : (Fin m → ℝ) → Fin n → ℝ} (h : IsTwoLayerMLP F) :
    IsMLP F := by
  obtain ⟨l, W₁, b₁, W₂, b₂, rfl⟩ := h
  exact .layer W₁ b₁ (.affine W₂ b₂)

theorem IsMLP.comp_affine {l m n : ℕ} {F : (Fin m → ℝ) → Fin n → ℝ} (hF : IsMLP F)
    (W : Matrix (Fin m) (Fin l) ℝ) (b : Fin m → ℝ) : IsMLP fun x => F (W *ᵥ x + b) := by
  cases hF with
  | affine W' b' =>
    convert IsMLP.affine (W' * W) (W' *ᵥ b + b') using 2 with x
    simp only [mulVec_add, mulVec_mulVec, add_assoc]
  | layer W' b' hF =>
    convert IsMLP.layer (W' * W) (W' *ᵥ b + b') hF using 4 with x
    rw [mulVec_add, mulVec_mulVec, add_assoc]

/-- **Section 4.1, the composition of perceptrons** (`gin:mlp-composition`). Multi-layer perceptrons
represent the composition of functions: the composition of two of them is one. -/
theorem IsMLP.comp {l m n : ℕ} {F : (Fin m → ℝ) → Fin n → ℝ} {G : (Fin l → ℝ) → Fin m → ℝ}
    (hF : IsMLP F) (hG : IsMLP G) : IsMLP fun x => F (G x) := by
  induction hG with
  | affine W b => exact hF.comp_affine W b
  | layer W b _ ih => exact .layer W b (ih hF)

/-! ### Corollary 6 with perceptrons -/

/-- **Section 4.1, universal functions of multisets by perceptrons** (`gin:mlp-sum`). Let the elements be in
a finite set of vectors. For each bound on the size and each function `g` of multisets there are multi-layer
perceptrons `f` and `φ` with `g X = φ (∑ x ∈ X, f x)`. -/
theorem exists_mlp_sum {m n : ℕ} {S : Set (Fin m → ℝ)} (hS : S.Finite) (B : ℕ) :
    ∃ f : (Fin m → ℝ) → Fin 1 → ℝ, IsTwoLayerMLP f ∧
      ∀ g : Multiset (Fin m → ℝ) → Fin n → ℝ, ∃ φ, IsTwoLayerMLP φ ∧
        ∀ X, (∀ x ∈ X, x ∈ S) → X.card ≤ B → g X = φ (sumPool f X) := by
  obtain ⟨f₀, hf₀⟩ := exists_sumPool_injOn hS.countable Nat.one_pos B
  obtain ⟨f, hf, hff⟩ := exists_isTwoLayerMLP_eqOn hS f₀
  refine ⟨f, hf, fun g => ?_⟩
  let D : Set (Multiset (Fin m → ℝ)) := {X | (∀ x ∈ X, x ∈ S) ∧ X.card ≤ B}
  have hD : D.Finite := Multiset.finite_card_le_of_subset hS B
  have hinj : Set.InjOn (sumPool f) D :=
    hf₀.congr fun X hX => (sumPool_congr fun x hx => hff x (hX.1 x hx)).symm
  obtain ⟨φ₀, hφ₀⟩ := hinj.exists_factor g
  obtain ⟨φ, hφ, hφφ⟩ := exists_isTwoLayerMLP_eqOn (hD.image (sumPool f)) φ₀
  exact ⟨φ, hφ, fun X hX hXB =>
    (hφ₀ X ⟨hX, hXB⟩).trans (hφφ _ ⟨X, ⟨hX, hXB⟩, rfl⟩).symm⟩

/-- **Section 4.1, Corollary 6 by perceptrons** (`gin:mlp-pair`). Let the features be in a finite set of
vectors. For each irrational `ε`, each bound on the size and each function `g` of a feature and a multiset
there are multi-layer perceptrons `f` and `φ` with `g c X = φ ((1 + ε) f c + ∑ x ∈ X, f x)`. -/
theorem exists_mlp_pair {m n : ℕ} {S : Set (Fin m → ℝ)} (hS : S.Finite) (B : ℕ) {ε : ℝ}
    (hε : Irrational ε) :
    ∃ f : (Fin m → ℝ) → Fin 1 → ℝ, IsTwoLayerMLP f ∧
      ∀ g : (Fin m → ℝ) → Multiset (Fin m → ℝ) → Fin n → ℝ, ∃ φ, IsTwoLayerMLP φ ∧
        ∀ c ∈ S, ∀ X, (∀ x ∈ X, x ∈ S) → X.card ≤ B → g c X = φ ((1 + ε) • f c + sumPool f X) := by
  obtain ⟨f₀, hf₀⟩ := exists_pair_injOn hS.countable Nat.one_pos B
  obtain ⟨f, hf, hff⟩ := exists_isTwoLayerMLP_eqOn hS f₀
  refine ⟨f, hf, fun g => ?_⟩
  let D : Set ((Fin m → ℝ) × Multiset (Fin m → ℝ)) :=
    {p | p.1 ∈ S ∧ (∀ x ∈ p.2, x ∈ S) ∧ p.2.card ≤ B}
  have hD : D.Finite := (hS.prod (Multiset.finite_card_le_of_subset hS B)).subset
    fun p hp => ⟨hp.1, hp.2⟩
  have hinj : Set.InjOn (fun p : (Fin m → ℝ) × Multiset (Fin m → ℝ) =>
      (1 + ε) • f p.1 + sumPool f p.2) D := (hf₀ ε hε).congr fun p hp => by
    simp only [hff p.1 hp.1, sumPool_congr fun x hx => hff x (hp.2.1 x hx)]
  obtain ⟨φ₀, hφ₀⟩ := hinj.exists_factor fun p => g p.1 p.2
  obtain ⟨φ, hφ, hφφ⟩ := exists_isTwoLayerMLP_eqOn
    (hD.image fun p => (1 + ε) • f p.1 + sumPool f p.2) φ₀
  exact ⟨φ, hφ, fun c hc X hX hXB =>
    (hφ₀ (c, X) ⟨hc, hX, hXB⟩).trans (hφφ _ ⟨(c, X), ⟨hc, hX, hXB⟩, rfl⟩).symm⟩

end Gin
