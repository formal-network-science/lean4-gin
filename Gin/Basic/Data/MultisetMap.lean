module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Sym.Card

/-! # Multisets: images under related maps, and finiteness of the multisets of bounded size -/

@[expose] public section

namespace Multiset

variable {α β γ δ : Type*}

/-- If the images of `s` and `t` under `l` and `l'` agree, and `h a = h' b` whenever `l a = l' b`, then
the images under `h` and `h'` agree. -/
theorem map_eq_map_of_imp {s : Multiset α} {t : Multiset β} {l : α → γ} {l' : β → γ} {h : α → δ}
    {h' : β → δ} (hst : s.map l = t.map l') (H : ∀ a ∈ s, ∀ b ∈ t, l a = l' b → h a = h' b) :
    s.map h = t.map h' := by
  rw [← rel_eq, rel_map] at hst ⊢
  exact hst.mono H

theorem finite_card_le [Finite α] (B : ℕ) : {s : Multiset α | s.card ≤ B}.Finite := by
  have h : {s : Multiset α | s.card ≤ B} =
      ⋃ n ∈ Finset.range (B + 1), Set.range (fun s : Sym α n => (s : Multiset α)) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_range, Finset.mem_range, exists_prop]
    exact ⟨fun hs => ⟨s.card, by omega, ⟨s, rfl⟩, rfl⟩,
      fun ⟨n, hn, t, ht⟩ => by rw [← ht, Sym.card_coe]; omega⟩
  rw [h]
  have := Fintype.ofFinite α
  classical
  exact Set.Finite.biUnion (Finset.finite_toSet _) fun n _ => Set.finite_range _

/-- The multisets of bounded size with elements in a finite set are finitely many. -/
theorem finite_card_le_of_subset {S : Set α} (hS : S.Finite) (B : ℕ) :
    {s : Multiset α | (∀ a ∈ s, a ∈ S) ∧ s.card ≤ B}.Finite := by
  have := hS.to_subtype
  refine ((finite_card_le (α := S) B).image (map Subtype.val)).subset fun s hs => ?_
  refine ⟨s.attach.map fun a => ⟨a.1, hs.1 a.1 a.2⟩, by simpa using hs.2, ?_⟩
  rw [map_map]
  exact attach_map_val s

theorem sum_map_eq_toFinsupp_sum [DecidableEq α] (s : Multiset α) (f : α → ℝ) :
    (s.map f).sum = (toFinsupp s).sum fun a k => (k : ℝ) * f a := by
  rw [Finset.sum_multiset_map_count, Finsupp.sum, toFinsupp_support]
  exact Finset.sum_congr rfl fun a _ => by rw [nsmul_eq_mul, toFinsupp_apply]

end Multiset

/-- A function that is injective on a set factors every function on this set. -/
theorem Set.InjOn.exists_factor {α β γ : Type*} [Nonempty β] {F : α → γ} {s : Set α}
    (h : Set.InjOn F s) (g : α → β) : ∃ φ : γ → β, ∀ x ∈ s, g x = φ (F x) :=
  ⟨Function.extend (s.domRestrict F) (s.domRestrict g) fun _ => Classical.arbitrary β, fun x hx =>
    ((Set.injOn_iff_injective.mp h).extend_apply (s.domRestrict g) _ ⟨x, hx⟩).symm⟩
