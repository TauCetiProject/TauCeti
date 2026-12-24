/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Restrict.Basic
import TauCeti.RepresentationTheory.KLR.Cyclotomic.Vanishing

/-!
# Cyclotomic vanishing for arbitrary colour sets

For any content `β` and colour `c`, the cyclotomic algebra `R^Λ(β + mα_c)` is zero for
all sufficiently large `m`, even when the colour type is infinite. This is the algebraic
vanishing used for local nilpotency of cyclotomic induction along a colour.

All the contents in this family are supported on the single finite set
`insert c β.support`. Computing their algebras on that set allows the uniform finite-colour
vanishing theorem to apply. Restricting separately to each content's support would not by
itself give a bound uniform in `m`.

The result holds over every commutative coefficient ring, for every weight and all parameters.
It uses `CyclotomicQuiverHeckeAlgebra.exists_forall_subsingleton_corner` and the finite-colour
comparison `ContentCyclotomicQuiverHeckeAlgebra.algEquivOfEmbedding`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4, Lemma 4.3.
-/

public section

noncomputable section

namespace TauCeti.KLR.ContentCyclotomicQuiverHeckeAlgebra

variable {I k : Type*} [DecidableEq I] [CommRing k] {A : SymmetrizableDatum I}

/-- **Vanishing along a colour for arbitrary colour sets.** For each content `β` and colour
`c` there is a bound `N` such that the cyclotomic algebra `R^Λ(β + mα_c)` is zero for every
`m ≥ N`. Neither finiteness of the colour type nor homogeneity of the parameters is required. -/
theorem exists_forall_subsingleton (P : Parameters A k) (Λ : I → ℕ)
    (β : I →₀ ℕ) (c : I) :
    ∃ N, ∀ m, N ≤ m →
      Subsingleton (ContentCyclotomicQuiverHeckeAlgebra P Λ (β + Finsupp.single c m)) := by
  let S := insert c β.support
  let f : S ↪ I := Function.Embedding.subtype (· ∈ S)
  let β' := β.subtypeDomain (· ∈ S)
  let c' : S := ⟨c, Finset.mem_insert_self _ _⟩
  have hβ : β'.embDomain f = β := by
    rw [← Finsupp.extendDomain_eq_embDomain_subtype]
    exact Finsupp.extendDomain_subtypeDomain β (fun a ha => Finset.mem_insert_of_mem ha)
  obtain ⟨N, hN⟩ := CyclotomicQuiverHeckeAlgebra.exists_forall_subsingleton_corner
    (P.restrict f) (fun a => Λ (f a)) β' c'
  refine ⟨N, fun m hm => ?_⟩
  have hμ : (β' + Finsupp.single c' m).embDomain f = β + Finsupp.single c m := by
    rw [Finsupp.embDomain_add, hβ, Finsupp.embDomain_single]
    rfl
  exact (algEquivOfEmbedding f (fun i j => (P.Q_restrict f i j).symm)
    (fun _ => rfl) hμ).toEquiv.subsingleton_congr.mpr (hN m hm _)

end TauCeti.KLR.ContentCyclotomicQuiverHeckeAlgebra
