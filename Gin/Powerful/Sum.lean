module

public import Gin.Basic.NumberTheory.DigitSums
public import Gin.Framework
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.Irrational

/-! # Section 4.1: the sum represents universal functions of multisets -/

@[expose] public section

namespace Gin

open Finset

universe u v

section Pool

variable {𝒳 𝒴 : Type*} {ι : Type*}

theorem sumPool_apply (f : 𝒳 → ι → ℝ) (X : Multiset 𝒳) (i : ι) :
    sumPool f X i = (X.map fun x => f x i).sum := by
  induction X using Multiset.induction_on with
  | empty => simp [sumPool]
  | cons x X ih => simp_all [sumPool]

theorem sumPool_map (f : 𝒴 → ι → ℝ) (g : 𝒳 → 𝒴) (X : Multiset 𝒳) :
    sumPool f (X.map g) = sumPool (fun x => f (g x)) X := by
  rw [sumPool, sumPool, Multiset.map_map]
  rfl

theorem sumPool_congr {f f' : 𝒳 → ι → ℝ} {X : Multiset 𝒳} (h : ∀ x ∈ X, f x = f' x) :
    sumPool f X = sumPool f' X := congrArg Multiset.sum (Multiset.map_congr rfl h)

theorem sumPool_nodes {V : Type*} [Fintype V] (f : 𝒳 → ι → ℝ) (h : V → 𝒳) :
    sumPool f (nodes h) = ∑ v, f (h v) := by
  rw [nodes, sumPool_map]
  rfl

end Pool

section Code

variable {𝒳 : Type u}

/-- The function of the proof of Lemma 5: `f x = N^(-Z x)`, in each coordinate. -/
noncomputable def code (Z : 𝒳 → ℕ) (N n : ℕ) (x : 𝒳) : Fin n → ℝ := fun _ => ((N : ℝ) ^ Z x)⁻¹

theorem sumPool_code_apply [DecidableEq 𝒳] (Z : 𝒳 → ℕ) (N n : ℕ) (X : Multiset 𝒳) (i : Fin n) :
    sumPool (code Z N n) X i =
      (Multiset.toFinsupp X).sum fun x k => (k : ℝ) * ((N : ℝ) ^ Z x)⁻¹ := by
  rw [sumPool_apply]
  exact Multiset.sum_map_eq_toFinsupp_sum X fun x => ((N : ℝ) ^ Z x)⁻¹

/-- The multiplicities in a multiset of fewer than `N` elements are the digits of the sum in the
base `N`. -/
theorem sumPool_code_injOn {Z : 𝒳 → ℕ} (hZ : Function.Injective Z) (N : ℕ) {n : ℕ} (hn : 0 < n) :
    Set.InjOn (sumPool (code Z N n)) {X | X.card < N} := fun X hX Y hY h => by
  classical
  have h1 := congrFun h ⟨0, hn⟩
  rw [sumPool_code_apply, sumPool_code_apply] at h1
  exact Multiset.toFinsupp.injective (Finsupp.eq_of_sum_mul_inv_pow_eq hZ
    (fun x => (Multiset.count_le_card x X).trans_lt hX)
    (fun x => (Multiset.count_le_card x Y).trans_lt hY) h1)

/-- **Lemma 5** (`theorem:sum`). On a countable `𝒳` there is `f` such that the sum `∑ x ∈ X, f x` is
different for each multiset `X` of bounded size, and every function `g` of such multisets is
`φ (∑ x ∈ X, f x)` for some `φ`. -/
theorem lemma5 [Countable 𝒳] {n : ℕ} (hn : 0 < n) (B : ℕ) :
    ∃ f : 𝒳 → Fin n → ℝ, Set.InjOn (sumPool f) {X | X.card ≤ B} ∧
      ∀ {β : Type v} [Nonempty β] (g : Multiset 𝒳 → β), ∃ φ : (Fin n → ℝ) → β,
        ∀ X, X.card ≤ B → g X = φ (sumPool f X) := by
  obtain ⟨Z, hZ⟩ := exists_injective_nat 𝒳
  have h : Set.InjOn (sumPool (code Z (B + 1) n)) {X | X.card ≤ B} :=
    (sumPool_code_injOn hZ (B + 1) hn).mono fun X hX => Nat.lt_succ_of_le hX
  exact ⟨code Z (B + 1) n, h, fun g => h.exists_factor g⟩

/-- `∑ x ∈ X, f x` is rational, for the function `f` of the proof of Lemma 5. -/
theorem sumPool_code_mem_range (Z : 𝒳 → ℕ) (N n : ℕ) (X : Multiset 𝒳) (i : Fin n) :
    ∃ q : ℚ, sumPool (code Z N n) X i = q := by
  rw [sumPool_apply]
  refine ⟨(X.map fun x => ((N : ℚ) ^ Z x)⁻¹).sum, ?_⟩
  rw [← Rat.coe_castHom, map_multiset_sum, Multiset.map_map]
  simp [code]

/-- The infinitely many `ε` of Corollary 6. -/
theorem infinite_irrational : {ε : ℝ | Irrational ε}.Infinite :=
  dense_irrational.infinite

/-- The proof of Corollary 6: if `ε` is irrational, then `(1 + ε) f c + ∑ x ∈ X, f x` determines `c` and
`X`. -/
theorem code_pair_injOn {Z : 𝒳 → ℕ} (hZ : Function.Injective Z) {N : ℕ} (hN : 2 ≤ N) {n : ℕ}
    (hn : 0 < n) {ε : ℝ} (hε : Irrational ε) :
    Set.InjOn (fun p : 𝒳 × Multiset 𝒳 => (1 + ε) • code Z N n p.1 + sumPool (code Z N n) p.2)
      {p | p.2.card < N} := by
  rintro ⟨c, X⟩ hX ⟨c', X'⟩ hX' h
  by_cases hc : c = c'
  · -- The first case: the sums over `X` and `X'` are equal.
    subst hc
    exact Prod.ext rfl (sumPool_code_injOn hZ N hn hX hX' (add_left_cancel h))
  · -- The second case: `ε (f c - f c')` is irrational, and the other side is rational.
    exfalso
    have h1 := congrFun h ⟨0, hn⟩
    obtain ⟨q, hq⟩ := sumPool_code_mem_range Z N n X ⟨0, hn⟩
    obtain ⟨q', hq'⟩ := sumPool_code_mem_range Z N n X' ⟨0, hn⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hq, hq', code] at h1
    let r : ℚ := ((N : ℚ) ^ Z c)⁻¹
    let r' : ℚ := ((N : ℚ) ^ Z c')⁻¹
    have hr : (r : ℝ) = ((N : ℝ) ^ Z c)⁻¹ := by simp [r]
    have hr' : (r' : ℝ) = ((N : ℝ) ^ Z c')⁻¹ := by simp [r']
    rw [← hr, ← hr'] at h1
    have hne : r - r' ≠ 0 := sub_ne_zero.mpr fun h => hc (hZ
      (Nat.pow_right_injective hN (by exact_mod_cast inv_injective h)))
    have h2 : ε * ((r - r' : ℚ) : ℝ) = ((r' + q' - (r + q) : ℚ) : ℝ) := by
      push_cast
      linarith
    exact (hε.mul_ratCast hne).ne_rat _ h2

/-- **Corollary 6** (`lemma:gin-wl`). On a countable `𝒳` there is `f` such that, for infinitely many `ε`,
all the irrational numbers among them, `(1 + ε) f c + ∑ x ∈ X, f x` is different for each pair of an element
`c` and a multiset `X` of bounded size, and every function `g` of such pairs is
`φ ((1 + ε) f c + ∑ x ∈ X, f x)` for some `φ`. -/
theorem corollary6 [Countable 𝒳] {n : ℕ} (hn : 0 < n) (B : ℕ) :
    ∃ (f : 𝒳 → Fin n → ℝ) (S : Set ℝ), S.Infinite ∧ {ε | Irrational ε} ⊆ S ∧ ∀ ε ∈ S,
      Set.InjOn (fun p : 𝒳 × Multiset 𝒳 => (1 + ε) • f p.1 + sumPool f p.2) {p | p.2.card ≤ B} ∧
      ∀ {β : Type v} [Nonempty β] (g : 𝒳 → Multiset 𝒳 → β), ∃ φ : (Fin n → ℝ) → β,
        ∀ c X, X.card ≤ B → g c X = φ ((1 + ε) • f c + sumPool f X) := by
  obtain ⟨Z, hZ⟩ := exists_injective_nat 𝒳
  refine ⟨code Z (B + 2) n, {ε | Irrational ε}, infinite_irrational, subset_rfl, fun ε hε => ?_⟩
  have h : Set.InjOn (fun p : 𝒳 × Multiset 𝒳 => (1 + ε) • code Z (B + 2) n p.1 +
      sumPool (code Z (B + 2) n) p.2) {p | p.2.card ≤ B} :=
    (code_pair_injOn hZ (N := B + 2) (by omega) hn hε).mono
      fun p hp => (Nat.lt_succ_of_le hp).trans (Nat.lt_succ_self _)
  refine ⟨h, fun {β} _ g => ?_⟩
  obtain ⟨φ, hφ⟩ := h.exists_factor fun p => g p.1 p.2
  exact ⟨φ, fun c X hX => hφ (c, X) hX⟩

/-- Extend a function on a subset by zero. Its sum over a multiset of elements of the subset is the sum of
the function over the multiset in the subtype. -/
theorem sumPool_extend {S : Set 𝒳} [DecidablePred (· ∈ S)] {ι : Type*} (f : S → ι → ℝ) (X : Multiset 𝒳)
    (hX : ∀ x ∈ X, x ∈ S) :
    sumPool (fun x => if h : x ∈ S then f ⟨x, h⟩ else 0) X =
      sumPool f (X.attach.map fun a => ⟨a.1, hX a.1 a.2⟩) := by
  rw [sumPool_map]
  conv_lhs => rw [← X.attach_map_val, sumPool_map]
  exact sumPool_congr fun a _ => dite_eq_left (hX a.1 a.2)

theorem eq_of_attach_map_eq {S : Set 𝒳} {X X' : Multiset 𝒳} (hX : ∀ x ∈ X, x ∈ S)
    (hX' : ∀ x ∈ X', x ∈ S) (h : (X.attach.map fun a => (⟨a.1, hX a.1 a.2⟩ : S)) =
      X'.attach.map fun a => ⟨a.1, hX' a.1 a.2⟩) : X = X' := by
  have h1 := congrArg (Multiset.map Subtype.val) h
  rw [Multiset.map_map, Multiset.map_map] at h1
  exact (X.attach_map_val.symm.trans h1).trans X'.attach_map_val

/-- The injectivity of Lemma 5 for a countable subset of any set. -/
theorem exists_sumPool_injOn {S : Set 𝒳} (hS : S.Countable) {n : ℕ} (hn : 0 < n) (B : ℕ) :
    ∃ f : 𝒳 → Fin n → ℝ, Set.InjOn (sumPool f) {X | (∀ x ∈ X, x ∈ S) ∧ X.card ≤ B} := by
  classical
  have := hS.to_subtype
  obtain ⟨f, hf, -⟩ := lemma5.{u, 0} (𝒳 := S) hn B
  refine ⟨fun x => if h : x ∈ S then f ⟨x, h⟩ else 0, ?_⟩
  rintro X ⟨hX, hXB⟩ X' ⟨hX', hXB'⟩ h
  rw [sumPool_extend f X hX, sumPool_extend f X' hX'] at h
  exact eq_of_attach_map_eq hX hX' (hf
    (show (X.attach.map fun a => (⟨a.1, hX a.1 a.2⟩ : S)) ∈
      {Y : Multiset S | Y.card ≤ B} by simpa using hXB)
    (show (X'.attach.map fun a => (⟨a.1, hX' a.1 a.2⟩ : S)) ∈
      {Y : Multiset S | Y.card ≤ B} by simpa using hXB') h)

/-- The injectivity of Corollary 6 for a countable subset of any set. -/
theorem exists_pair_injOn {S : Set 𝒳} (hS : S.Countable) {n : ℕ} (hn : 0 < n) (B : ℕ) :
    ∃ f : 𝒳 → Fin n → ℝ, ∀ ε, Irrational ε →
      Set.InjOn (fun p : 𝒳 × Multiset 𝒳 => (1 + ε) • f p.1 + sumPool f p.2)
        {p | p.1 ∈ S ∧ (∀ x ∈ p.2, x ∈ S) ∧ p.2.card ≤ B} := by
  classical
  have := hS.to_subtype
  obtain ⟨f, T, -, hT, hf⟩ := corollary6.{u, 0} (𝒳 := S) hn B
  refine ⟨fun x => if h : x ∈ S then f ⟨x, h⟩ else 0, fun ε hε => ?_⟩
  rintro ⟨c, X⟩ ⟨hc, hX, hXB⟩ ⟨c', X'⟩ ⟨hc', hX', hXB'⟩ h
  have h1 := (hf ε (hT hε)).1
    (show (⟨c, hc⟩, X.attach.map fun a => ⟨a.1, hX a.1 a.2⟩) ∈
      {p : S × Multiset S | p.2.card ≤ B} by simpa using hXB)
    (show (⟨c', hc'⟩, X'.attach.map fun a => ⟨a.1, hX' a.1 a.2⟩) ∈
      {p : S × Multiset S | p.2.card ≤ B} by simpa using hXB') (by
      simp only [dite_eq_left hc, dite_eq_left hc', sumPool_extend f X hX,
        sumPool_extend f X' hX'] at h
      exact h)
  obtain ⟨h2, h3⟩ := Prod.mk.inj h1
  exact Prod.ext (congrArg Subtype.val h2) (eq_of_attach_map_eq hX hX' h3)

end Code

section OneHot

variable {m : ℕ}

/-- **Section 4, one-hot encodings and similarity** (`gin:one-hot-similarity`). The labels of the
Weisfeiler–Lehman test "are essentially one-hot encodings and thus cannot capture the similarity between
subtrees": the inner product of the encodings of two labels says only whether they are equal. -/
theorem oneHot_dotProduct (i j : Fin m) :
    oneHot i ⬝ᵥ oneHot j = if i = j then 1 else 0 := by
  rw [oneHot, single_dotProduct, one_mul, oneHot, Pi.single_apply]

theorem sumPool_oneHot_apply (X : Multiset (Fin m)) (i : Fin m) :
    sumPool oneHot X i = X.count i := by
  rw [sumPool_apply]
  induction X using Multiset.induction_on with
  | empty => simp
  | cons j X ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons, oneHot, Pi.single_apply]
    push_cast
    ring

/-- **Section 4.1, one-hot encodings** (`gin:one-hot`). The sum of the one-hot encodings of the elements
of a multiset determines the multiset, without a function applied before. -/
theorem sumPool_oneHot_injective : Function.Injective (sumPool (oneHot (m := m))) := fun X Y h => by
  classical
  ext i
  have := congrFun h i
  rw [sumPool_oneHot_apply, sumPool_oneHot_apply] at this
  convert Nat.cast_injective (R := ℝ) this

/-- **Section 4.1, one-hot encodings in the first layer** (`gin:one-hot-pair`). With one-hot encodings and
an irrational `ε`, `(1 + ε) c + ∑ x ∈ X, x` determines `c` and `X`. -/
theorem oneHot_pair_injective {ε : ℝ} (hε : Irrational ε) :
    Function.Injective fun p : Fin m × Multiset (Fin m) =>
      (1 + ε) • oneHot p.1 + sumPool oneHot p.2 := by
  classical
  rintro ⟨c, X⟩ ⟨c', X'⟩ h
  by_cases hc : c = c'
  · subst hc
    exact Prod.ext rfl (sumPool_oneHot_injective (add_left_cancel h))
  · exfalso
    have h1 := congrFun h c
    simp only [Pi.add_apply, Pi.smul_apply, sumPool_oneHot_apply, oneHot, Pi.single_eq_same,
      Pi.single_eq_of_ne hc, smul_eq_mul, mul_one, mul_zero, zero_add] at h1
    refine hε.ne_rat ((X'.count c : ℚ) - X.count c - 1) ?_
    push_cast
    linarith

end OneHot

end Gin
