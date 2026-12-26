module

public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Hornik, Stinchcombe, White 1989, Theorem 2.5: exact representation on finite sets -/

@[expose] public section

namespace External.Hornik1989

open Finset Matrix Filter Topology

/-- Definition 2.3: a squashing function is a nondecreasing function from `ℝ` to `[0, 1]` with the limits
`0` at `-∞` and `1` at `∞`. -/
structure IsSquashing (Ψ : ℝ → ℝ) : Prop where
  monotone : Monotone Ψ
  mem_Icc : ∀ t, Ψ t ∈ Set.Icc 0 1
  tendsto_atBot : Tendsto Ψ atBot (𝓝 0)
  tendsto_atTop : Tendsto Ψ atTop (𝓝 1)

/-- Step 1 of the proof of Theorem 2.5: the points are the values of an increasing sequence of real
numbers. The hidden unit `k + 1` is `0` up to the point `k` and `1` from the point `k + 1` on, and its
weight is `g (k + 1) - g k`. -/
theorem step1 {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) {M : ℝ} (hM : 0 < M) (h0 : Ψ (-M) = 0)
    (h1 : Ψ M = 1) {s : ℕ} (t : ℕ → ℝ) (g : ℕ → Fin s → ℝ) : ∀ n : ℕ,
    (∀ i < n, t i < t (i + 1)) → ∃ (a c : Fin (n + 1) → ℝ) (β : Fin (n + 1) → Fin s → ℝ),
      (∀ i ≤ n, ∑ j, Ψ (a j * t i + c j) • β j = g i) ∧
        ∀ u, t n ≤ u → ∑ j, Ψ (a j * u + c j) • β j = g n
  | 0, _ => ⟨fun _ => 0, fun _ => M, fun _ => g 0,
      fun i hi => by obtain rfl : i = 0 := by omega
                     simp [h1],
      fun u _ => by simp [h1]⟩
  | n + 1, ht => by
    obtain ⟨a, c, β, h, h'⟩ := step1 hΨ hM h0 h1 t g n fun i hi => ht i (by omega)
    have hd : 0 < t (n + 1) - t n := sub_pos.mpr (ht n (Nat.lt_succ_self n))
    have hmono : ∀ i ≤ n, t i ≤ t n := fun i hi => by
      induction n, hi using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih =>
        clear h h' a c β hd
        have : ∀ j, i ≤ j → j ≤ m + 1 → t i ≤ t j := fun j hj => by
          induction j, hj using Nat.le_induction with
          | base => exact fun _ => le_rfl
          | succ j hj ih' => exact fun hj' => (ih' (by omega)).trans (ht j (by omega)).le
        exact this _ (by omega) le_rfl
    -- The affine function with the value `-M` at `t n` and `M` at `t (n + 1)`.
    let a' : ℝ := 2 * M / (t (n + 1) - t n)
    let c' : ℝ := -M - a' * t n
    have ha' : 0 < a' := by positivity
    have hle : ∀ u, u ≤ t n → Ψ (a' * u + c') = 0 := fun u hu => by
      have h2 : a' * u + c' ≤ -M := by
        have := mul_le_mul_of_nonneg_left hu ha'.le
        change a' * u + (-M - a' * t n) ≤ -M
        linarith
      exact le_antisymm ((hΨ.monotone h2).trans h0.le) (hΨ.mem_Icc _).1
    have hge : ∀ u, t (n + 1) ≤ u → Ψ (a' * u + c') = 1 := fun u hu => by
      have h2 : M ≤ a' * u + c' := by
        have h3 : a' * t (n + 1) + c' = M := by
          change 2 * M / (t (n + 1) - t n) * t (n + 1) +
            (-M - 2 * M / (t (n + 1) - t n) * t n) = M
          field_simp
          ring
        have := mul_le_mul_of_nonneg_left hu ha'.le
        linarith
      exact le_antisymm (hΨ.mem_Icc _).2 (h1.ge.trans (hΨ.monotone h2))
    have hlast : ∀ u, t (n + 1) ≤ u → ∑ j : Fin (n + 2),
        Ψ ((Fin.snoc a a' : Fin (n + 2) → ℝ) j * u + (Fin.snoc c c' : Fin (n + 2) → ℝ) j) •
          (Fin.snoc β (g (n + 1) - g n) : Fin (n + 2) → Fin s → ℝ) j = g (n + 1) := fun u hu => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [h' u ((sub_pos.mp hd).le.trans hu), hge u hu, one_smul, add_sub_cancel]
    refine ⟨Fin.snoc a a', Fin.snoc c c', Fin.snoc β (g (n + 1) - g n), fun i hi => ?_, hlast⟩
    rcases Nat.le_succ_iff.mp hi with hi | rfl
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [h i hi, hle _ (hmono i hi), zero_smul, add_zero]
    · exact hlast _ le_rfl

/-- Step 2 of the proof of Theorem 2.5: some `p` separates the points, since the vectors `q` with
`q · (x - y) = 0` for some `x ≠ y` are in a finite union of hyperplanes. -/
theorem step2 {r : ℕ} (S : Finset (Fin r → ℝ)) :
    ∃ p : Fin r → ℝ, Set.InjOn (fun x => p ⬝ᵥ x) S := by
  classical
  let f : S.offDiag → Module.Dual ℝ (Fin r → ℝ) := fun d =>
    { toFun := fun q => q ⬝ᵥ (d.1.1 - d.1.2)
      map_add' := fun q q' => add_dotProduct q q' _
      map_smul' := fun c q => smul_dotProduct c q _ }
  obtain ⟨p, hp⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f fun d =>
    ⟨d.1.1 - d.1.2, fun h => (mem_offDiag.mp d.2).2.2
      (sub_eq_zero.mp (dotProduct_self_eq_zero.mp h))⟩
  refine ⟨p, fun x hx y hy hxy => ?_⟩
  by_contra hne
  refine hp ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hne⟩⟩ ?_
  change p ⬝ᵥ (x - y) = 0
  rw [dotProduct_sub]
  exact sub_eq_zero.mpr hxy

/-- **Theorem 2.5.** Let `x₁, …, x_n` be distinct points of `ℝ^r` and `g` any function. If the squashing
function `Ψ` achieves `0` and `1`, then a network with one hidden layer of `n` units,
`x ↦ ∑ j, Ψ (A_j x) β_j` with `A_j` affine, is equal to `g` at these points. The output is in `ℝ^s`, as in
the remark after the theorem, and the points are the elements of a finite set. -/
theorem theorem2_5 {Ψ : ℝ → ℝ} (hΨ : IsSquashing Ψ) (h0 : ∃ t, Ψ t = 0) (h1 : ∃ t, Ψ t = 1)
    {r s : ℕ} (S : Finset (Fin r → ℝ)) (g : (Fin r → ℝ) → Fin s → ℝ) :
    ∃ (w : Fin S.card → Fin r → ℝ) (b : Fin S.card → ℝ) (β : Fin S.card → Fin s → ℝ),
      ∀ x ∈ S, ∑ j, Ψ (w j ⬝ᵥ x + b j) • β j = g x := by
  classical
  -- `Ψ` is `0` at `-M` and `1` at `M`.
  obtain ⟨M, hM, h0, h1⟩ : ∃ M > 0, Ψ (-M) = 0 ∧ Ψ M = 1 := by
    obtain ⟨t₀, h0⟩ := h0
    obtain ⟨t₁, h1⟩ := h1
    refine ⟨|t₀| + |t₁| + 1, by positivity, ?_, ?_⟩
    · refine le_antisymm ((hΨ.monotone ?_).trans h0.le) (hΨ.mem_Icc _).1
      linarith [neg_abs_le t₀, abs_nonneg t₁]
    · refine le_antisymm (hΨ.mem_Icc _).2 (h1.ge.trans (hΨ.monotone ?_))
      linarith [le_abs_self t₁, abs_nonneg t₀]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨0, 0, 0, by simp⟩
  obtain ⟨p, hp⟩ := step2 S
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hS.card_pos.ne'
  -- The points, in the increasing order of `p · x`.
  have hT : (S.image fun x => p ⬝ᵥ x).card = n + 1 := by rw [card_image_of_injOn hp, hn]
  let e := (S.image fun x => p ⬝ᵥ x).orderEmbOfFin hT
  have he : ∀ i, ∃ x ∈ S, p ⬝ᵥ x = e i := fun i => mem_image.mp (orderEmbOfFin_mem _ hT i)
  choose y hyS hy using he
  let t : ℕ → ℝ := fun i => if h : i < n + 1 then e ⟨i, h⟩ else 0
  let γ : ℕ → Fin s → ℝ := fun i => if h : i < n + 1 then g (y ⟨i, h⟩) else 0
  obtain ⟨a, c, β, h, -⟩ := step1 hΨ hM h0 h1 t γ n fun i hi => by
    simp only [t, show i < n + 1 by omega, show i + 1 < n + 1 by omega, dite_true]
    exact e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
  rw [hn]
  refine ⟨fun j => a j • p, c, β, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, e i = p ⬝ᵥ x := by
    have : p ⬝ᵥ x ∈ Set.range e := by
      rw [range_orderEmbOfFin]
      exact mem_coe.mpr (mem_image_of_mem _ hx)
    exact this
  have hyx : y i = x := hp (hyS i) hx ((hy i).trans hi)
  have h2 := h i (Nat.lt_succ_iff.mp i.2)
  simp only [t, γ, i.2, dite_true, Fin.eta, hyx, hi] at h2
  simpa only [smul_dotProduct, smul_eq_mul] using h2

end External.Hornik1989
