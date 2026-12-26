module

public import Gin.Framework

/-! # Section 4: graph neural networks are at most as powerful as the Weisfeiler–Lehman test -/

@[expose] public section

namespace Gin

open Finset

universe u v w

variable {V₁ : Type v} {V₂ : Type w} [Fintype V₁] [Fintype V₂] {H : ℕ → Type u}
  {G₁ : SimpleGraph V₁} {x₁ : V₁ → H 0} {G₂ : SimpleGraph V₂} {x₂ : V₂ → H 0}

/-- The induction of the proof of Lemma 2: if two nodes have the same label after `k` iterations, then
they have the same feature after `k` layers. The two nodes may be in different graphs, so that one function
maps the labels to the features on both graphs. -/
theorem feature_eq_of_label_eq (T : WLTest (H 0)) (N : GNN H) (k : ℕ) (v₁ : V₁) (v₂ : V₂)
    (h : T.label G₁ x₁ k v₁ = T.label G₂ x₂ k v₂) :
    N.feature G₁ x₁ k v₁ = N.feature G₂ x₂ k v₂ := by
  induction k generalizing v₁ v₂ with
  | zero => exact T.init_injective h
  | succ k ih =>
    obtain ⟨h1, h2⟩ := T.label_succ_eq_iff.mp h
    simp only [GNN.feature, ih v₁ v₂ h1, nbhd_eq_nbhd ih h2]

/-- **Lemma 2** (`theorem:upper`). If a graph neural network with `K` layers maps two graphs to different
embeddings, then the Weisfeiler–Lehman test also decides that they are not isomorphic, at the
iteration `K`. The paper takes two non-isomorphic graphs; the proof does not use it.

Departure from the paper: its induction compares two nodes of the same graph, and it then uses one
function `φ`, with `h_v^(i) = φ (l_v^(i))`, on both graphs. Here the induction compares nodes of the two
graphs (`feature_eq_of_label_eq`). The function `φ` maps the multiset of the labels at the iteration `K`
to that of the features, and the paper's multisets of neighborhoods are not needed. -/
theorem lemma2 (T : WLTest (H 0)) (N : GNN H) {K : ℕ} {β : Type*} (readout : Multiset (H K) → β)
    (h : N.embed readout G₁ x₁ ≠ N.embed readout G₂ x₂) : T.DecidesAt K G₁ x₁ G₂ x₂ :=
  fun hl => h (congrArg readout (nodes_eq_nodes (feature_eq_of_label_eq T N K) hl))

end Gin
