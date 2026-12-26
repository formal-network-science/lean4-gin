module

public import Gin.Preliminaries
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Countable

/-! # Section 4: countability propagates across the layers -/

@[expose] public section

namespace Gin

universe u v

/-- The bijection of the proof of Lemma 4 between `ℕ × ℕ` and `ℕ`, with `ℕ = {1, 2, …}`:
`(m, n) ↦ 2^(m-1) (2 n - 1)`. -/
def pairing (p : ℕ+ × ℕ+) : ℕ+ :=
  ⟨2 ^ (p.1.natPred) * (2 * p.2.natPred + 1), by positivity⟩

theorem pairing_eq (m n : ℕ+) : (pairing (m, n) : ℕ) = 2 ^ ((m : ℕ) - 1) * (2 * n - 1) := by
  have hn := n.pos
  simp only [pairing, PNat.mk_coe, PNat.natPred]
  congr 1
  omega

theorem pairing_bijective : Function.Bijective pairing := by
  constructor
  · rintro ⟨m, n⟩ ⟨m', n'⟩ h
    have h1 : 2 ^ m.natPred * (2 * n.natPred + 1) = 2 ^ m'.natPred * (2 * n'.natPred + 1) :=
      congrArg PNat.val h
    have key : ∀ a b c d : ℕ, 2 ^ a * (2 * b + 1) = 2 ^ c * (2 * d + 1) → a ≤ c → a = c ∧ b = d := by
      intro a b c d h hac
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hac
      rw [pow_add, mul_assoc] at h
      have h2 := Nat.eq_of_mul_eq_mul_left (by positivity) h
      rcases e with _ | e
      · simp only [pow_zero, one_mul] at h2
        exact ⟨rfl, by omega⟩
      · rw [pow_succ] at h2
        have : 2 ^ e * 2 * (2 * d + 1) = 2 * (2 ^ e * (2 * d + 1)) := by ring
        omega
    have h3 : m.natPred = m'.natPred ∧ n.natPred = n'.natPred := by
      rcases le_total m.natPred m'.natPred with hle | hle
      · exact key _ _ _ _ h1 hle
      · exact (key _ _ _ _ h1.symm hle).imp Eq.symm Eq.symm
    exact Prod.ext (PNat.natPred_injective h3.1) (PNat.natPred_injective h3.2)
  · intro k
    obtain ⟨a, b, hb, hk⟩ := Nat.exists_eq_two_pow_mul_odd (n := (k : ℕ)) k.ne_zero
    obtain ⟨c, rfl⟩ := hb
    exact ⟨(a.succPNat, c.succPNat), PNat.eq (by simp [pairing, hk])⟩

/-- `ℕ^k` is countable for every `k`, by induction from `ℕ × ℕ`. -/
theorem countable_pow : ∀ k : ℕ, ∃ f : (Fin k → ℕ+) → ℕ+, Function.Injective f
  | 0 => ⟨fun _ => 1, fun _ _ _ => Subsingleton.elim _ _⟩
  | k + 1 => by
    obtain ⟨f, hf⟩ := countable_pow k
    refine ⟨fun v => pairing (v 0, f (Fin.tail v)), fun v w h => ?_⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj (pairing_bijective.1 h)
    rw [← Fin.cons_self_tail v, ← Fin.cons_self_tail w, h1, hf h2]

/-- A finite power of a countable set is countable. -/
theorem countable_fin_fun {α : Type u} [Countable α] (k : ℕ) : Countable (Fin k → α) := by
  obtain ⟨g, hg⟩ := exists_injective_nat α
  obtain ⟨f, hf⟩ := countable_pow k
  have h : Function.Injective fun v : Fin k → α => f fun i => (g (v i)).succPNat :=
    fun v w h => funext fun i => hg (Nat.succPNat_injective (congrFun (hf h) i))
  exact h.countable

/-- The multisets of at most `B` elements of a countable set are countably many: sorting the elements by
their numbers `Z x`, and filling the list with a dummy element, embeds them into the lists of `B` elements
of `𝒳 ∪ {e}`. -/
theorem countable_multiset_card_le {𝒳 : Type u} [Countable 𝒳] (B : ℕ) :
    {X : Multiset 𝒳 | X.card ≤ B}.Countable := by
  obtain ⟨Z, hZ⟩ := exists_injective_nat 𝒳
  let : LinearOrder 𝒳 := LinearOrder.lift' Z hZ
  have := countable_fin_fun (α := Option 𝒳) B
  let h : Multiset 𝒳 → Fin B → Option 𝒳 := fun X i => X.sort[(i : ℕ)]?
  refine Set.MapsTo.countable_of_injOn (f := h) (t := Set.univ) (fun _ _ => Set.mem_univ _)
    (fun X hX Y hY hXY => ?_) Set.countable_univ
  have hsort : X.sort = Y.sort := List.ext_getElem? fun i => by
    by_cases hi : i < B
    · exact congrFun hXY ⟨i, hi⟩
    · have hX' : X.card ≤ B := hX
      have hY' : Y.card ≤ B := hY
      rw [List.getElem?_eq_none (by rw [Multiset.length_sort]; omega),
        List.getElem?_eq_none (by rw [Multiset.length_sort]; omega)]
  rw [← Multiset.sort_eq X (· ≤ ·), ← Multiset.sort_eq Y (· ≤ ·), hsort]

theorem countable_multiset_card_le_of_subset {α : Type u} {S : Set α} (hS : S.Countable) (B : ℕ) :
    {X : Multiset α | (∀ a ∈ X, a ∈ S) ∧ X.card ≤ B}.Countable := by
  have := hS.to_subtype
  refine ((countable_multiset_card_le (𝒳 := S) B).image (Multiset.map Subtype.val)).mono ?_
  rintro X ⟨hX, hXB⟩
  refine ⟨X.attach.map fun a => ⟨a.1, hX a.1 a.2⟩, by simpa using hXB, ?_⟩
  rw [Multiset.map_map]
  exact Multiset.attach_map_val X

variable {H : ℕ → Type u}

/-- The features of the nodes of the graphs with degrees at most `B` are in the spaces of the features. -/
theorem feature_mem_space (N : GNN H) {B : ℕ} {V : Type v} [Fintype V] {G : SimpleGraph V}
    (hG : ∀ v, (G.neighborSet v).ncard ≤ B) (x : V → H 0) (k : ℕ) (v : V) :
    N.feature G x k v ∈ N.space B k := by
  induction k generalizing v with
  | zero => exact Set.mem_univ _
  | succ k ih =>
    refine ⟨_, ih v, _, fun a ha => ?_, (card_nbhd _ _ _).trans_le (hG v), rfl⟩
    obtain ⟨u, -, rfl⟩ := mem_nbhd.mp ha
    exact ih u

/-- **Lemma 4** (`theorem:countability`). If the space of the input features is countable, then so is the
space of the features that each layer computes: the range of the layer on neighborhoods of bounded size, and
the set of the features of all the nodes of all the finite graphs.

Departure from the paper: its proof is about a function `g` of the multiset alone, and Equation (2.1)
computes a feature from a pair, the feature of the node and the multiset. The set of the pairs is
countable by the same two facts. -/
theorem lemma4 [Countable (H 0)] (N : GNN H) (k : ℕ) :
    (∀ B, (N.space B k).Countable) ∧
      {h | ∃ (V : Type v) (_ : Fintype V) (G : SimpleGraph V) (x : V → H 0) (v : V),
        N.feature G x k v = h}.Countable := by
  have hB : ∀ B, (N.space B k).Countable := fun B => by
    induction k with
    | zero => exact Set.countable_univ
    | succ k ih =>
      refine ((ih.prod (countable_multiset_card_le_of_subset ih B)).image
        fun p => N.combine k p.1 (N.aggregate k p.2)).mono ?_
      rintro _ ⟨c, hc, X, hX, hXB, rfl⟩
      exact ⟨(c, X), ⟨hc, hX, hXB⟩, rfl⟩
  refine ⟨hB, (Set.countable_iUnion hB).mono ?_⟩
  rintro _ ⟨V, _, G, x, v, rfl⟩
  exact Set.mem_iUnion.mpr ⟨Fintype.card V, feature_mem_space N (ncard_neighborSet_le G) x k v⟩

/-- With finitely many input features, the space of the features on neighborhoods of bounded size is
finite. -/
theorem finite_space [Finite (H 0)] (N : GNN H) (B k : ℕ) : (N.space B k).Finite := by
  induction k with
  | zero => exact Set.finite_univ
  | succ k ih =>
    refine ((ih.prod (Multiset.finite_card_le_of_subset ih B)).image
      fun p => N.combine k p.1 (N.aggregate k p.2)).subset ?_
    rintro _ ⟨c, hc, X, hX, hXB, rfl⟩
    exact ⟨(c, X), ⟨hc, hX, hXB⟩, rfl⟩

end Gin
