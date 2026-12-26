module

public import Gin.Basic.Data.MultisetMap
public import Gin.Defs
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import NetworkScience.ForMathlib.Data.Multiset.MapEq

/-! # Section 2: graph neural networks and the Weisfeiler–Lehman test -/

@[expose] public section

namespace Gin

open Finset Matrix

universe u v w

section Nbhd

variable {V : Type v} [Fintype V] {α β : Type*}

theorem mem_nbhd {G : SimpleGraph V} {h : V → α} {v : V} {a : α} :
    a ∈ nbhd G h v ↔ ∃ u, G.Adj v u ∧ h u = a := by
  classical
  simp [nbhd]

theorem nbhd_eq_map (G : SimpleGraph V) (h : V → α) (g : α → β) (v : V) :
    nbhd G (fun u => g (h u)) v = (nbhd G h v).map g := by
  classical
  simp only [nbhd, Multiset.map_map]
  rfl

theorem nodes_eq_map (h : V → α) (g : α → β) : nodes (fun u => g (h u)) = (nodes h).map g := by
  simp only [nodes, Multiset.map_map]
  rfl

theorem card_nodes (h : V → α) : (nodes h).card = Fintype.card V := by
  simp [nodes]

theorem mem_nodes {h : V → α} {a : α} : a ∈ nodes h ↔ ∃ v, h v = a := by
  simp [nodes]

theorem card_nbhd_le (G : SimpleGraph V) (h : V → α) (v : V) :
    (nbhd G h v).card ≤ Fintype.card V := by
  classical
  rw [nbhd, Multiset.card_map]
  exact card_le_univ _

theorem nbhd_ne_zero {G : SimpleGraph V} {v : V} (hv : ∃ u, G.Adj v u) (h : V → α) :
    nbhd G h v ≠ 0 := by
  obtain ⟨u, hu⟩ := hv
  exact fun h0 => Multiset.notMem_zero (h u) (h0 ▸ mem_nbhd.mpr ⟨u, hu, rfl⟩)

/-- The neighborhoods in decidable form, for computations. -/
theorem nbhd_eq (G : SimpleGraph V) [DecidableRel G.Adj] (h : V → α) (v : V) :
    nbhd G h v = ({u | G.Adj v u} : Finset V).val.map h := by
  unfold nbhd
  congr 2
  ext u
  simp

/-- The neighborhood of a node has as many elements as the node has neighbors. -/
theorem card_nbhd (G : SimpleGraph V) (h : V → α) (v : V) :
    (nbhd G h v).card = (G.neighborSet v).ncard := by
  classical
  rw [nbhd_eq, Multiset.card_map, Finset.card_val, ← Set.ncard_coe_finset]
  congr 1
  ext u
  simp

theorem ncard_neighborSet_le (G : SimpleGraph V) (v : V) :
    (G.neighborSet v).ncard ≤ Fintype.card V :=
  (card_nbhd G id v).symm.trans_le (card_nbhd_le G id v)

theorem sum_nbhd [AddCommMonoid α] (G : SimpleGraph V) [DecidableRel G.Adj] (h : V → α) (v : V) :
    (nbhd G h v).sum = ∑ u with G.Adj v u, h u := by
  rw [nbhd_eq]
  rfl

variable {V' : Type w} [Fintype V'] {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- Values that depend on labels take equal multisets of labels in two neighborhoods to equal multisets
of values. -/
theorem nbhd_eq_nbhd {L : Type*} {l : V → L} {l' : V' → L} {h : V → α} {h' : V' → α}
    (H : ∀ u u', l u = l' u' → h u = h' u') {v : V} {v' : V'} (hl : nbhd G l v = nbhd G' l' v') :
    nbhd G h v = nbhd G' h' v' :=
  Multiset.map_eq_map_of_imp hl fun a _ b _ => H a b

theorem nodes_eq_nodes {L : Type*} {l : V → L} {l' : V' → L} {h : V → α} {h' : V' → α}
    (H : ∀ u u', l u = l' u' → h u = h' u') (hl : nodes l = nodes l') : nodes h = nodes h' :=
  Multiset.map_eq_map_of_imp hl fun a _ b _ => H a b

theorem nbhd_iso (e : G ≃g G') (h : V' → α) (v : V) :
    nbhd G' h (e v) = nbhd G (fun u => h (e u)) v := by
  classical
  have : ({u | G'.Adj (e v) u} : Finset V') = ({u | G.Adj v u} : Finset V).map e.toEquiv.toEmbedding := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_map]
    refine ⟨fun hu => ⟨e.symm u, ?_, by simp⟩, ?_⟩
    · rw [← e.map_adj_iff]
      simpa using hu
    · rintro ⟨u, hu, rfl⟩
      exact e.map_adj_iff.mpr hu
  rw [nbhd_eq, nbhd_eq, this, map_val, Multiset.map_map]
  rfl

theorem nodes_equiv (e : V ≃ V') (h : V' → α) : nodes (fun v => h (e v)) = nodes h := by
  rw [nodes, nodes, ← map_univ_equiv e, map_val, Multiset.map_map]
  rfl

/-- A star: a center, the node `0`, and `n` leaves. -/
def star (n : ℕ) : SimpleGraph (Fin (n + 1)) where
  Adj u v := u ≠ v ∧ (u = 0 ∨ v = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) : DecidableRel (star n).Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The neighborhood of the center of a star is the multiset of the values at the leaves. -/
theorem nbhd_star {n : ℕ} (c : α) (x : Fin n → α) :
    nbhd (star n) (Fin.cons c x : Fin (n + 1) → α) 0 = (univ : Finset (Fin n)).val.map x := by
  have h : ({u | (star n).Adj 0 u} : Finset (Fin (n + 1))) = univ.map (Fin.succEmb n) := by
    ext u
    refine Fin.cases ?_ (fun u => ?_) u <;> simp [star, Fin.succ_ne_zero, eq_comm]
  rw [nbhd_eq, h, map_val, Multiset.map_map]
  rfl

/-- Every multiset is the neighborhood of the center of a star. -/
theorem exists_nbhd_star (c : α) (X : Multiset α) :
    ∃ (n : ℕ) (x : Fin (n + 1) → α), x 0 = c ∧ nbhd (star n) x 0 = X := by
  refine ⟨X.toList.length, Fin.cons c X.toList.get, rfl, ?_⟩
  rw [nbhd_star, Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]

end Nbhd

section Networks

variable {V : Type v} [Fintype V]

/-- **Section 2, the pooling variant of GraphSAGE** (`eq:graphsage-agg`). Equation (2.2):
`a_v^(k+1) = MAX {ReLU(W h_u^(k)) : u ∈ 𝒩(v)}`, with any function to combine. -/
noncomputable def graphSage {d p : ℕ → ℕ} (W : ∀ k, Matrix (Fin (p k)) (Fin (d k)) ℝ)
    (φ : ∀ k, (Fin (d k) → ℝ) → (Fin (p k) → ℝ) → Fin (d (k + 1)) → ℝ) :
    GNN fun k => Fin (d k) → ℝ :=
  maxGNN (fun k h => relu (W k *ᵥ h)) φ

/-- **Section 2, graph convolutional networks** (`eq:gcn-agg`). Equation (2.3), as the paper writes it:
`h_v^(k+1) = ReLU(W MEAN {h_u^(k) : u ∈ 𝒩(v) ∪ {v}})`. -/
noncomputable def gcnFeature {d : ℕ → ℕ} (W : ∀ k, Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ)
    (G : SimpleGraph V) (x : V → Fin (d 0) → ℝ) : ∀ k, V → Fin (d k) → ℝ
  | 0 => x
  | k + 1 => fun v => relu (W k *ᵥ
      meanPool id (gcnFeature W G x k v ::ₘ nbhd G (gcnFeature W G x k) v))

/-- The graph convolutional network, Equation (2.3), as a network. -/
noncomputable def gcnGNN {d : ℕ → ℕ} (W : ∀ k, Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ) :
    GNN fun k => Fin (d k) → ℝ :=
  closedMeanGNN (fun _ => id) fun k h => relu (W k *ᵥ h)

/-- **Section 2, the form of a graph convolutional network** (`gin:gcn-form`). Equation (2.3) is of the
form of Equation (2.1). -/
theorem gcnFeature_eq_feature {d : ℕ → ℕ} (W : ∀ k, Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ)
    (G : SimpleGraph V) (x : V → Fin (d 0) → ℝ) (k : ℕ) :
    gcnFeature W G x k = (gcnGNN W).feature G x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext v
    simp only [gcnFeature, GNN.feature, ih]
    rfl

variable {H : ℕ → Type u}

/-- **Section 2, the `k`-hop neighborhood** (`gin:k-hop`). The feature `h_v^(k)` depends only on the
features of the nodes at most `k` steps away from `v` and on the edges at the nodes fewer than `k` steps
away. -/
theorem feature_eq_of_k_hop (N : GNN H) {G G' : SimpleGraph V} {x x' : V → H 0} (k : ℕ) {v : V}
    (hx : ∀ u, G.edist v u ≤ k → x u = x' u)
    (hG : ∀ u, G.edist v u < k → ∀ w, G.Adj u w ↔ G'.Adj u w) :
    N.feature G x k v = N.feature G' x' k v := by
  classical
  induction k generalizing v with
  | zero => exact hx v (by simp)
  | succ k ih =>
    have h1 : N.feature G x k v = N.feature G' x' k v :=
      ih (fun u hu => hx u (hu.trans (by exact_mod_cast Nat.le_succ k)))
        fun u hu => hG u (hu.trans (by exact_mod_cast Nat.lt_succ_self k))
    have hstep : ∀ u, G.Adj v u → ∀ w, G.edist v w ≤ G.edist u w + 1 := fun u hu w =>
      (G.edist_triangle (v := u)).trans (by
        rw [add_comm]
        exact add_le_add le_rfl (by simpa using SimpleGraph.edist_le hu.toWalk))
    have h2 : ∀ u, G.Adj v u → N.feature G x k u = N.feature G' x' k u := fun u hu =>
      ih (fun w hw => hx w ((hstep u hu w).trans (by push_cast; exact add_le_add hw le_rfl)))
        fun w hw => hG w (lt_of_le_of_lt (hstep u hu w) (by
          push_cast
          exact (ENat.add_lt_add_iff_right ENat.one_ne_top).mpr hw))
    have h3 : nbhd G (N.feature G x k) v = nbhd G' (N.feature G' x' k) v := by
      unfold nbhd
      have : ({u | G.Adj v u} : Finset V) = ({u | G'.Adj v u} : Finset V) :=
        filter_congr fun u _ => hG v (by simp) u
      rw [← this]
      exact Multiset.map_congr rfl fun u hu => h2 u (by simpa using hu)
    simp only [GNN.feature, h1, h3]

end Networks

namespace WLTest

variable {𝒳 : Type u} {V : Type v} {V' : Type w} [Fintype V] [Fintype V']

/-- A test exists: the label of a node after an iteration can be the pair of its label and the multiset
of the labels of its neighbors. -/
def canonicalLabel (𝒳 : Type u) : ℕ → Type u
  | 0 => 𝒳
  | k + 1 => canonicalLabel 𝒳 k × Multiset (canonicalLabel 𝒳 k)

/-- The test whose hash functions are the identity. -/
def canonical (𝒳 : Type u) : WLTest 𝒳 where
  Label := canonicalLabel 𝒳
  init := id
  init_injective := Function.injective_id
  hash _ := id
  hash_injective _ := Function.injective_id

/-- Two nodes have the same label after an iteration exactly when they had the same label, and their
neighbors the same multiset of labels. -/
theorem label_succ_eq_iff (T : WLTest 𝒳) {G : SimpleGraph V} {x : V → 𝒳} {G' : SimpleGraph V'}
    {x' : V' → 𝒳} {k : ℕ} {v : V} {v' : V'} :
    T.label G x (k + 1) v = T.label G' x' (k + 1) v' ↔
      T.label G x k v = T.label G' x' k v' ∧
        nbhd G (T.label G x k) v = nbhd G' (T.label G' x' k) v' :=
  (T.hash_injective k).eq_iff.trans Prod.mk_inj

/-- The labels of a test determine those of another. -/
theorem label_eq_of_label_eq (T T' : WLTest 𝒳) {G : SimpleGraph V} {x : V → 𝒳}
    {G' : SimpleGraph V'} {x' : V' → 𝒳} (k : ℕ) (v : V) (v' : V')
    (h : T.label G x k v = T.label G' x' k v') : T'.label G x k v = T'.label G' x' k v' := by
  induction k generalizing v v' with
  | zero => exact congrArg T'.init (T.init_injective h)
  | succ k ih =>
    obtain ⟨h1, h2⟩ := T.label_succ_eq_iff.mp h
    exact T'.label_succ_eq_iff.mpr ⟨ih v v' h1, nbhd_eq_nbhd ih h2⟩

/-- **Section 2, the hash functions** (`gin:hash`). Two tests, with their own injective hash functions,
make the same decision at each iteration. -/
theorem decidesAt_congr (T T' : WLTest 𝒳) (k : ℕ) (G : SimpleGraph V) (x : V → 𝒳)
    (G' : SimpleGraph V') (x' : V' → 𝒳) : T.DecidesAt k G x G' x' ↔ T'.DecidesAt k G x G' x' :=
  not_congr ⟨nodes_eq_nodes (T.label_eq_of_label_eq T' k),
    nodes_eq_nodes (T'.label_eq_of_label_eq T k)⟩

/-- **Section 2, isomorphic graphs** (`gin:sound`). The test never decides that two isomorphic graphs are
not isomorphic. -/
theorem not_decidesAt_of_isomorphic (T : WLTest 𝒳) {G : SimpleGraph V} {x : V → 𝒳}
    {G' : SimpleGraph V'} {x' : V' → 𝒳} (h : Isomorphic G x G' x') (k : ℕ) :
    ¬ T.DecidesAt k G x G' x' := by
  obtain ⟨e, he⟩ := h
  have key : ∀ k v, T.label G' x' k (e v) = T.label G x k v := fun k => by
    induction k with
    | zero => exact fun v => congrArg T.init (he v)
    | succ k ih =>
      intro v
      refine T.label_succ_eq_iff.mpr ⟨ih v, ?_⟩
      rw [nbhd_iso]
      exact congrArg (fun h => nbhd G h v) (funext ih)
  refine not_not_intro ?_
  rw [← nodes_equiv e.toEquiv]
  exact congrArg nodes (funext fun v => (key k v).symm)

/-- A decision stands at the later iterations. -/
theorem DecidesAt.mono {T : WLTest 𝒳} {G : SimpleGraph V} {x : V → 𝒳} {G' : SimpleGraph V'}
    {x' : V' → 𝒳} {k K : ℕ} (h : T.DecidesAt k G x G' x') (hK : k ≤ K) :
    T.DecidesAt K G x G' x' := by
  induction K, hK using Nat.le_induction with
  | base => exact h
  | succ K _ ih =>
    exact fun h' => ih (nodes_eq_nodes (fun _ _ h => (T.label_succ_eq_iff.mp h).1) h')

end WLTest

end Gin
