/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Cofinal
public import TauCeti.Order.PFilter.Generic
public import TauCeti.SetTheory.Forcing.Projection
public import TauCeti.SetTheory.Forcing.RegularCompletion

/-!
# Complete embeddings of preorders of forcing conditions

Let `P` and `Q` be preorders of forcing conditions, smaller conditions being stronger, and call two
conditions compatible when they have a common strengthening. A map `f : P → Q` is a *complete
embedding* when it is monotone, two conditions are compatible as soon as their images are, and
every condition `q` of `Q` has a *reduction* to `P`: a condition `p` such that the image of every
strengthening of `p` is compatible with `q`. Forcing with `Q` then includes forcing with `P`:
every generic filter `H` of `Q` pulls back to a generic filter `f ⁻¹' H` of `P`. Dense embeddings
are complete embeddings, and so is every map `f` right adjoint to a projection `g : Q → P`, that
is with `g q ≤ p ↔ q ≤ f p`: a reduction of `q` is `g q`. An instance is the inclusion `p ↦ (p, 1)`
of a factor `P` into a product `P × Q` whose other factor has a weakest condition `1`, right
adjoint to the projection to `P`.

On the side of Boolean completions, complete embeddings are exactly the maps that extend to a
complete homomorphism of the completions. For completion maps `e : P → B` and `e' : Q → C` into
complete Boolean algebras, a complete embedding `f` induces the complete homomorphism
`b ↦ ⨆ {e' (f p) | e p ≤ b}` from `B` to `C`; it sends `e p` to `e' (f p)`, it is injective, so
it identifies `B` with a complete subalgebra of `C`, and it is the only `sSup`-preserving map
sending each `e p` to `e' (f p)`. Conversely, a monotone map `f` admitting a complete homomorphism
`φ : B → C` with `φ (e p) = e' (f p)` for every `p` is a complete embedding.

The pullback of generic filters is stated for an arbitrary family `𝒟` of tests of `P`, as needed
over a ground model where only the dense sets of the ground are tests: `H` has to meet the
downward closures of the images of the tests, and `𝒟` has to contain the dense *pair tests*
deciding the compatibility of two conditions.

## Main declarations

* `TauCeti.Forcing.IsCompleteEmbedding`: complete embeddings of preorders of conditions.
* `TauCeti.Forcing.isCompleteEmbedding_id`, `TauCeti.Forcing.IsCompleteEmbedding.comp`,
  `TauCeti.Forcing.isCompleteEmbedding_of_isCoinitial_range`,
  `TauCeti.Forcing.IsProjection.isCompleteEmbedding_of_gc`,
  `TauCeti.Forcing.isCompleteEmbedding_prodMk_left_of_isTop`,
  `TauCeti.Forcing.isCompleteEmbedding_prodMk_right_of_isTop`: identities, composites, dense
  embeddings, right adjoints of projections and the factor inclusions of a product.
* `TauCeti.Forcing.IsProjection.exists_le_and_le_iff_of_gc`: compatibility with the image of a
  right adjoint of a projection.
* `TauCeti.Forcing.IsCompleteEmbedding.isCoinitialFor_lowerClosure_image`,
  `TauCeti.Forcing.IsCompleteEmbedding.isCoinitial_lowerClosure_image`: a set dense below `p` is
  sent to a set predense below `f p`, and a dense set to a predense set.
* `TauCeti.Forcing.IsCompleteEmbedding.sepLE_apply_apply`: complete embeddings preserve the
  separative preorder.
* `TauCeti.Forcing.IsCompleteEmbedding.exists_coe_eq_preimage_and_isGeneric`,
  `TauCeti.Forcing.IsCompleteEmbedding.exists_coe_eq_preimage_and_isGeneric_setOf_isCoinitial`:
  the preimage of a generic filter is a generic filter.
* `TauCeti.Forcing.IsCompleteEmbedding.completeLatticeHom`: the induced complete homomorphism of
  completions, with `TauCeti.Forcing.IsCompleteEmbedding.completeLatticeHom_apply_apply`,
  `TauCeti.Forcing.IsCompleteEmbedding.injective_completeLatticeHom` and the uniqueness statement
  `TauCeti.Forcing.IsCompleteEmbedding.eq_completeLatticeHom`.
* `TauCeti.Forcing.isCompleteEmbedding_iff_exists_completeLatticeHom`: a monotone map is a
  complete embedding exactly when it extends to a complete homomorphism of completions.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter VII, §7 (complete embeddings, reductions, and the preimage of a generic filter).
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Chapters 7 and 14 (complete
  subalgebras and complete embeddings).
-/

public section

open Order Set

namespace TauCeti.Forcing

variable {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R] {f : P → Q}

/-! ### Complete embeddings -/

/-- A map `f : P → Q` between preorders of forcing conditions is a *complete embedding* when it is
monotone, two conditions are compatible (have a common strengthening) as soon as their images are,
and every condition `q` of `Q` has a *reduction* to `P`: a condition `p` such that the image of
every strengthening of `p` is compatible with `q`. -/
structure IsCompleteEmbedding (f : P → Q) : Prop where
  /-- A complete embedding is monotone. -/
  monotone : Monotone f
  /-- Two conditions whose images are compatible are compatible. -/
  exists_le_le_of_exists_le_le_apply {p p' : P} :
    (∃ s, s ≤ f p ∧ s ≤ f p') → ∃ r, r ≤ p ∧ r ≤ p'
  /-- Every condition of `Q` has a reduction to `P`. -/
  exists_reduction (q : Q) : ∃ p, ∀ p' ≤ p, ∃ s, s ≤ f p' ∧ s ≤ q

namespace IsCompleteEmbedding

variable (hf : IsCompleteEmbedding f) {p p' : P}
include hf

/-- Along a complete embedding, two conditions are compatible exactly when their images are. -/
theorem exists_le_le_apply_iff :
    (∃ s, s ≤ f p ∧ s ≤ f p') ↔ ∃ r, r ≤ p ∧ r ≤ p' :=
  ⟨hf.exists_le_le_of_exists_le_le_apply, fun ⟨r, hrp, hrp'⟩ ↦
    ⟨f r, hf.monotone hrp, hf.monotone hrp'⟩⟩

/-- **Complete embeddings send sets dense below `p` to sets predense below `f p`.** If a set `D`
of conditions is dense below `p`, then every strengthening of `f p` is compatible with the image of
a member of `D`, that is, the downward closure of `f '' D` is dense below `f p`. -/
theorem isCoinitialFor_lowerClosure_image {D : Set P} (hD : IsCoinitialFor (Iic p) D) :
    IsCoinitialFor (Iic (f p)) (lowerClosure (f '' D) : Set Q) := by
  refine TauCeti.isCoinitialFor_lowerClosure_iff.2 fun s hs ↦ ?_
  obtain ⟨p₀, hp₀⟩ := hf.exists_reduction s
  -- the reduction `p₀` of `s` is compatible with `p`, as their images are
  obtain ⟨r, hrp₀, hrp⟩ := hf.exists_le_le_of_exists_le_le_apply <|
    (hp₀ p₀ le_rfl).imp fun _ ht ↦ ⟨ht.1, ht.2.trans (mem_Iic.1 hs)⟩
  obtain ⟨d, hdD, hdr⟩ := hD (mem_Iic.2 hrp)
  obtain ⟨t, htd, hts⟩ := hp₀ d (hdr.trans hrp₀)
  exact ⟨f d, mem_image_of_mem f hdD, t, hts, htd⟩

/-- **Complete embeddings send dense sets to predense sets.** If `D` is a dense set of conditions,
then every condition of `Q` is compatible with the image of a member of `D`, that is, the downward
closure of `f '' D` is dense. -/
theorem isCoinitial_lowerClosure_image {D : Set P} (hD : IsCoinitial D) :
    IsCoinitial (lowerClosure (f '' D) : Set Q) := by
  refine TauCeti.isCoinitial_lowerClosure_iff.2 fun q ↦ ?_
  obtain ⟨p₀, hp₀⟩ := hf.exists_reduction q
  obtain ⟨d, hdD, hdp₀⟩ := hD p₀
  obtain ⟨s, hsd, hsq⟩ := hp₀ d hdp₀
  exact ⟨f d, mem_image_of_mem f hdD, s, hsq, hsd⟩

/-- **Complete embeddings preserve the separative preorder.** If every strengthening of `p` is
compatible with `p'`, then every strengthening of `f p` is compatible with `f p'`. -/
theorem sepLE_apply_apply (h : SepLE p p') : SepLE (f p) (f p') := by
  refine sepLE_iff.2 fun s hs ↦ ?_
  obtain ⟨_, ⟨d, hdp', rfl⟩, t, hts, htd⟩ := TauCeti.isCoinitialFor_lowerClosure_iff.1
    (hf.isCoinitialFor_lowerClosure_image (D := Iic p') fun r hr ↦
      (sepLE_iff.1 h r (mem_Iic.1 hr)).imp fun _ hd ↦ ⟨mem_Iic.2 hd.2, hd.1⟩) s hs
  exact ⟨t, hts, htd.trans (hf.monotone (mem_Iic.1 hdp'))⟩

end IsCompleteEmbedding

/-- The identity is a complete embedding. -/
theorem isCompleteEmbedding_id : IsCompleteEmbedding (id : P → P) where
  monotone := monotone_id
  exists_le_le_of_exists_le_le_apply h := h
  exists_reduction q := ⟨q, fun p' hp' ↦ ⟨p', le_rfl, hp'⟩⟩

/-- A composite of complete embeddings is a complete embedding. -/
theorem IsCompleteEmbedding.comp {g : Q → R} (hg : IsCompleteEmbedding g)
    (hf : IsCompleteEmbedding f) : IsCompleteEmbedding (g ∘ f) where
  monotone := hg.monotone.comp hf.monotone
  exists_le_le_of_exists_le_le_apply h :=
    hf.exists_le_le_of_exists_le_le_apply (hg.exists_le_le_of_exists_le_le_apply h)
  exists_reduction r := by
    -- a reduction to `P` of a reduction `q` of `r` to `Q` is a reduction of `r`
    obtain ⟨q, hq⟩ := hg.exists_reduction r
    obtain ⟨p, hp⟩ := hf.exists_reduction q
    refine ⟨p, fun p' hp' ↦ ?_⟩
    obtain ⟨s, hsf, hsq⟩ := hp p' hp'
    obtain ⟨t, hts, htr⟩ := hq s hsq
    exact ⟨t, hts.trans (hg.monotone hsf), htr⟩

/-- A *dense embedding*, a monotone map with dense range such that two conditions are compatible
as soon as their images are, is a complete embedding. This applies in particular to a monotone
order-reflecting map with dense range. -/
theorem isCompleteEmbedding_of_isCoinitial_range (hf : Monotone f)
    (hc : ∀ p p', (∃ s, s ≤ f p ∧ s ≤ f p') → ∃ r, r ≤ p ∧ r ≤ p')
    (hd : IsCoinitial (range f)) : IsCompleteEmbedding f where
  monotone := hf
  exists_le_le_of_exists_le_le_apply := hc _ _
  exists_reduction q := by
    obtain ⟨_, ⟨p, rfl⟩, hpq⟩ := hd q
    exact ⟨p, fun p' hp' ↦ ⟨f p', le_rfl, (hf hp').trans hpq⟩⟩

section Adjoint

variable {g : Q → P}

/-- **Compatibility with the image of a right adjoint of a projection.** If `f` is right adjoint to
a projection `g`, then a condition `q` is compatible with `f p` exactly when `g q` is compatible
with `p`. -/
theorem IsProjection.exists_le_and_le_iff_of_gc (hg : IsProjection g) (gc : GaloisConnection g f)
    {p : P} {q : Q} : (∃ s, s ≤ f p ∧ s ≤ q) ↔ ∃ r, r ≤ p ∧ r ≤ g q := by
  constructor
  · rintro ⟨s, hsp, hsq⟩
    exact ⟨g s, gc.l_le hsp, hg.monotone hsq⟩
  · rintro ⟨r, hrp, hrq⟩
    obtain ⟨s, hsq, hsr⟩ := hg.exists_le_apply_le hrq
    exact ⟨s, gc.le_u (hsr.trans hrp), hsq⟩

/-- **A right adjoint of a projection is a complete embedding.** If `g q ≤ p ↔ q ≤ f p` for a
projection `g`, then `f` is a complete embedding, a reduction of `q` being `g q`. -/
theorem IsProjection.isCompleteEmbedding_of_gc (hg : IsProjection g) (gc : GaloisConnection g f) :
    IsCompleteEmbedding f where
  monotone := gc.monotone_u
  exists_le_le_of_exists_le_le_apply := fun ⟨s, hs, hs'⟩ ↦ ⟨g s, gc.l_le hs, gc.l_le hs'⟩
  exists_reduction q := ⟨g q, fun p hp ↦ (hg.exists_le_and_le_iff_of_gc gc).2 ⟨p, le_rfl, hp⟩⟩

end Adjoint

/-- If `q₀` is a weakest condition of `Q`, then `p ↦ (p, q₀)` is a complete embedding of `P` into
the product `P × Q`. -/
theorem isCompleteEmbedding_prodMk_left_of_isTop {q₀ : Q} (hq₀ : IsTop q₀) :
    IsCompleteEmbedding (fun p : P ↦ (p, q₀)) :=
  isProjection_fst.isCompleteEmbedding_of_gc fun _ _ ↦
    ⟨fun h ↦ Prod.le_def.2 ⟨h, hq₀ _⟩, fun h ↦ (Prod.le_def.1 h).1⟩

/-- If `p₀` is a weakest condition of `P`, then `q ↦ (p₀, q)` is a complete embedding of `Q` into
the product `P × Q`. -/
theorem isCompleteEmbedding_prodMk_right_of_isTop {p₀ : P} (hp₀ : IsTop p₀) :
    IsCompleteEmbedding (Prod.mk p₀ : Q → P × Q) :=
  isProjection_snd.isCompleteEmbedding_of_gc fun _ _ ↦
    ⟨fun h ↦ Prod.le_def.2 ⟨hp₀ _, h⟩, fun h ↦ (Prod.le_def.1 h).2⟩

/-! ### Pulling back generic filters -/

namespace IsCompleteEmbedding

variable (hf : IsCompleteEmbedding f)
include hf

/-- **Generic filters pull back along complete embeddings, for families of tests.** Let `𝒟` be a
family of subsets of `P` containing, for all conditions `p` and `p'`, the pair test of the
conditions lying below both or incompatible with one of them. If a filter `H` of `Q` meets the
downward closure of the image of every test of `𝒟`, then the preimage `f ⁻¹' H` is a filter of `P`
meeting every test of `𝒟`. -/
theorem exists_coe_eq_preimage_and_isGeneric {H : PFilter Q} {𝒟 : Set (Set P)}
    (h𝒟 : ∀ p p' : P,
      {r | (r ≤ p ∧ r ≤ p') ∨ (¬∃ s, s ≤ r ∧ s ≤ p) ∨ ¬∃ s, s ≤ r ∧ s ≤ p'} ∈ 𝒟)
    (hH : H.IsGeneric ((fun D ↦ (lowerClosure (f '' D) : Set Q)) '' 𝒟)) :
    ∃ G : PFilter P, (G : Set P) = f ⁻¹' H ∧ G.IsGeneric 𝒟 := by
  have key : ∀ D ∈ 𝒟, ∃ p ∈ D, f p ∈ H := fun D hD ↦ by
    obtain ⟨q, hq, hqD⟩ := hH.exists_mem (mem_image_of_mem _ hD)
    obtain ⟨_, ⟨p, hp, rfl⟩, hqp⟩ := mem_lowerClosure.1 hqD
    exact ⟨p, hp, H.mem_of_le hqp hq⟩
  have hF : IsPFilter (f ⁻¹' (H : Set Q)) := by
    refine .of_def ?_ (fun p hp p' hp' ↦ ?_) fun hpp' hp ↦ H.mem_of_le (hf.monotone hpp') hp
    · obtain ⟨q, -⟩ := H.nonempty
      obtain ⟨p, -⟩ := hf.exists_reduction q
      obtain ⟨d, -, hd⟩ := key _ (h𝒟 p p)
      exact ⟨d, hd⟩
    -- the filter `H` meets the image of the pair test of `p` and `p'` at some `f d`, and `d`
    -- cannot be incompatible with `p` or `p'`, since `f d`, `f p` and `f p'` all lie in `H`
    obtain ⟨d, hd, hdH⟩ := key _ (h𝒟 p p')
    have hc : ∀ {p''}, f p'' ∈ H → ∃ s, s ≤ d ∧ s ≤ p'' := fun hp'' ↦
      let ⟨s, _, hsd, hsp''⟩ := H.directed _ hdH _ hp''
      hf.exists_le_le_of_exists_le_le_apply ⟨s, hsd, hsp''⟩
    rcases hd with hd | hd | hd
    · exact ⟨d, hdH, hd⟩
    · exact (hd (hc hp)).elim
    · exact (hd (hc hp')).elim
  refine ⟨hF.toPFilter, hF.coe_toPFilter, PFilter.isGeneric_iff.2 fun D hD ↦ ?_⟩
  obtain ⟨p, hp, hpH⟩ := key D hD
  exact ⟨p, hF.mem_toPFilter.2 hpH, hp⟩

/-- **Generic filters pull back along complete embeddings.** If a filter `H` of `Q` meets every
dense set of `Q`, then the preimage `f ⁻¹' H` is a filter of `P` meeting every dense set of
`P`. -/
theorem exists_coe_eq_preimage_and_isGeneric_setOf_isCoinitial {H : PFilter Q}
    (hH : H.IsGeneric {D | IsCoinitial D}) :
    ∃ G : PFilter P, (G : Set P) = f ⁻¹' H ∧ G.IsGeneric {D | IsCoinitial D} :=
  hf.exists_coe_eq_preimage_and_isGeneric isCoinitial_setOf_le_and_le_or_not_compatible
    (hH.subset (image_subset_iff.2 fun _ hD ↦ hf.isCoinitial_lowerClosure_image hD))

end IsCompleteEmbedding

/-! ### Complete homomorphisms of completions -/

section Completion

variable {B C : Type*}

namespace IsCompleteEmbedding

variable (hf : IsCompleteEmbedding f)
include hf

/-- Let `e' : Q → C` be a completion map. The image of `f p` lies below `c` as soon as every
strengthening of `p` can be strengthened to a condition `d` with the image of `f d` below `c`. -/
theorem le_of_forall_le_exists_le [BooleanAlgebra C] (e' : CompletionMap Q C) {p : P} {c : C}
    (h : ∀ r ≤ p, ∃ d ≤ r, e' (f d) ≤ c) : e' (f p) ≤ c := by
  refine e'.le_of_forall_le_exists_le fun s hs ↦ ?_
  obtain ⟨_, ⟨d, hd, rfl⟩, t, hts, htd⟩ := TauCeti.isCoinitialFor_lowerClosure_iff.1
    (hf.isCoinitialFor_lowerClosure_image (D := {d | e' (f d) ≤ c}) fun r hr ↦
      (h r (mem_Iic.1 hr)).imp fun _ hd ↦ ⟨hd.2, hd.1⟩) s hs
  exact ⟨t, hts, (OrderHomClass.mono e' htd).trans hd⟩

variable [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C] (e : CompletionMap P B)
  (e' : CompletionMap Q C)

private theorem iSup₂_le_iSup_iSup₂ {ι : Sort*} (b : ι → B) :
    ⨆ (p) (_ : e p ≤ ⨆ i, b i), e' (f p) ≤ ⨆ (i) (p) (_ : e p ≤ b i), e' (f p) := by
  refine iSup₂_le fun p hp ↦ hf.le_of_forall_le_exists_le e' fun r hr ↦ ?_
  obtain ⟨d, hdr, i, hd⟩ := e.apply_le_iSup_iff.1 hp r hr
  exact ⟨d, hdr, le_iSup_of_le i (le_iSup₂_of_le d hd le_rfl)⟩

private theorem iSup₂_iSup {ι : Sort*} (b : ι → B) :
    ⨆ (p) (_ : e p ≤ ⨆ i, b i), e' (f p) = ⨆ (i) (p) (_ : e p ≤ b i), e' (f p) :=
  le_antisymm (iSup₂_le_iSup_iSup₂ hf e e' b) <|
    iSup_le fun i ↦ iSup₂_mono' fun p hp ↦ ⟨p, hp.trans (le_iSup b i), le_rfl⟩

private theorem iSup₂_compl (b : B) :
    ⨆ (p) (_ : e p ≤ bᶜ), e' (f p) = (⨆ (p) (_ : e p ≤ b), e' (f p))ᶜ := by
  refine (IsCompl.of_eq ?_ ?_).compl_eq.symm
  · -- the images of conditions below `b` and below `bᶜ` are disjoint
    simp only [iSup_inf_eq, inf_iSup_eq, iSup_eq_bot]
    refine fun p hp p' hp' ↦ _root_.disjoint_iff.1 <| e'.disjoint_iff.2 fun h ↦
      e.disjoint_iff.1 ((disjoint_compl_right (a := b)).mono hp' hp)
        (hf.exists_le_le_of_exists_le_le_apply h)
  · -- every condition of `Q` is compatible with the image of a condition below `b` or `bᶜ`
    refine eq_top_iff.2 <| e'.le_of_forall_le_imp_le fun q _ ↦
      e'.le_of_forall_le_exists_le fun s _ ↦ ?_
    obtain ⟨p₀, hp₀⟩ := hf.exists_reduction s
    obtain ⟨p, hpp₀, hp⟩ : ∃ p ≤ p₀, e p ≤ b ∨ e p ≤ bᶜ := by
      by_cases h : e p₀ ⊓ b = ⊥
      · exact ⟨p₀, le_rfl, .inr (le_compl_iff_disjoint_right.2 (_root_.disjoint_iff.2 h))⟩
      · exact (e.exists_le_apply_le_of_inf_ne_bot h).imp fun _ h ↦ ⟨h.1, .inl h.2⟩
    obtain ⟨t, htp, hts⟩ := hp₀ p hpp₀
    refine ⟨t, hts, (OrderHomClass.mono e' htp).trans ?_⟩
    exact hp.elim (fun h ↦ le_sup_of_le_left (le_iSup₂_of_le p h le_rfl))
      fun h ↦ le_sup_of_le_right (le_iSup₂_of_le p h le_rfl)

private theorem iSup₂_iInf {ι : Sort*} (b : ι → B) :
    ⨆ (p) (_ : e p ≤ ⨅ i, b i), e' (f p) = ⨅ i, ⨆ (p) (_ : e p ≤ b i), e' (f p) := by
  -- the complement-dual of `iSup₂_iSup`, through `⨅ i, b i = (⨆ i, (b i)ᶜ)ᶜ`
  rw [← compl_compl (⨅ i, b i), compl_iInf, iSup₂_compl hf e e', iSup₂_iSup hf e e', compl_iSup]
  simp only [iSup₂_compl hf e e', compl_compl]

/-- The complete homomorphism of completions induced by a complete embedding `f : P → Q`, for
completion maps `e : P → B` and `e' : Q → C` into complete Boolean algebras: an element `b` is sent
to the supremum of the images `e' (f p)` of the conditions `p` with `e p ≤ b`
(`TauCeti.Forcing.IsCompleteEmbedding.completeLatticeHom_apply`). It sends `e p` to `e' (f p)`,
it is injective, and it is the only `sSup`-preserving map doing so. -/
def completeLatticeHom : CompleteLatticeHom B C where
  toFun b := ⨆ (p) (_ : e p ≤ b), e' (f p)
  map_sSup' s := by
    rw [sSup_image', sSup_eq_iSup', iSup₂_iSup hf e e']
  map_sInf' s := by
    rw [sInf_image', sInf_eq_iInf', iSup₂_iInf hf e e']

theorem completeLatticeHom_apply (b : B) :
    (hf.completeLatticeHom e e') b = ⨆ (p) (_ : e p ≤ b), e' (f p) :=
  (rfl)

/-- The complete homomorphism induced by a complete embedding `f` sends `e p` to `e' (f p)`. -/
@[simp]
theorem completeLatticeHom_apply_apply (p : P) : (hf.completeLatticeHom e e') (e p) = e' (f p) := by
  rw [completeLatticeHom_apply]
  refine le_antisymm (iSup₂_le fun r hr ↦ ?_) (le_iSup₂_of_le p le_rfl le_rfl)
  exact e'.le_iff.2 (hf.sepLE_apply_apply (e.le_iff.1 hr))

/-- The complete homomorphism induced by a complete embedding is injective. -/
theorem injective_completeLatticeHom : Function.Injective ⇑(hf.completeLatticeHom e e') :=
  e.injective_of_forall_ne_bot fun p ↦ by
    rw [completeLatticeHom_apply_apply]
    exact e'.ne_bot (f p)

/-- **Uniqueness of the induced homomorphism.** A map `B → C` preserving suprema and sending each
`e p` to `e' (f p)` is the complete homomorphism induced by the complete embedding `f`. -/
theorem eq_completeLatticeHom {F : Type*} [FunLike F B C] [sSupHomClass F B C] {φ : F}
    (h : ∀ p, φ (e p) = e' (f p)) : ⇑φ = ⇑(hf.completeLatticeHom e e') := by
  ext b
  conv_lhs => rw [← e.iSup₂_regularLowerSet b]
  simp only [map_iSup, h, CompletionMap.mem_regularLowerSet, completeLatticeHom_apply]

end IsCompleteEmbedding

variable [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C] (e : CompletionMap P B)
  (e' : CompletionMap Q C)

/-- **Complete homomorphisms of completions give complete embeddings.** Let `e : P → B` and
`e' : Q → C` be completion maps into complete Boolean algebras. A monotone map `f : P → Q` is a
complete embedding as soon as some complete homomorphism `φ : B → C` sends each `e p` to
`e' (f p)`. -/
theorem isCompleteEmbedding_of_apply_eq {F : Type*} [FunLike F B C]
    [CompleteLatticeHomClass F B C] (hf : Monotone f) (φ : F) (h : ∀ p, φ (e p) = e' (f p)) :
    IsCompleteEmbedding f where
  monotone := hf
  exists_le_le_of_exists_le_le_apply {p p'} hc := by
    refine e.inf_ne_bot_iff.1 fun hpp' ↦ e'.inf_ne_bot_iff.2 hc ?_
    rw [← h, ← h, ← map_inf, hpp', map_bot]
  exists_reduction q := by
    -- the least element `b` of `B` whose image lies above `e' q` is nonzero, and any condition
    -- whose image lies below `b` is a reduction of `q`
    set b := sInf {b | e' q ≤ φ b}
    have hqb : e' q ≤ φ b := by
      rw [map_sInf]
      exact le_sInf (forall_mem_image.2 fun _ hb ↦ hb)
    have hb : b ≠ ⊥ := fun hb ↦ e'.ne_bot q (le_bot_iff.1 (by rwa [hb, map_bot] at hqb))
    obtain ⟨p, hp⟩ := e.exists_le hb
    refine ⟨p, fun p' hp' ↦ by_contra fun hc ↦ e.not_le_compl_of_le (p := p') (b := e p') le_rfl ?_⟩
    have hqp' : e' q ≤ φ (e p')ᶜ := by
      rw [map_compl', h]
      exact (e'.disjoint_iff.2 hc).le_compl_left
    exact ((OrderHomClass.mono e hp').trans hp).trans (sInf_le hqp')

/-- **Complete embeddings are the maps extending to complete homomorphisms of completions.** Let
`e : P → B` and `e' : Q → C` be completion maps into complete Boolean algebras. A map `f : P → Q`
is a complete embedding exactly when it is monotone and some complete homomorphism `φ : B → C`
sends each `e p` to `e' (f p)`; such a `φ` is then injective
(`TauCeti.Forcing.IsCompleteEmbedding.injective_completeLatticeHom`) and unique
(`TauCeti.Forcing.IsCompleteEmbedding.eq_completeLatticeHom`). -/
theorem isCompleteEmbedding_iff_exists_completeLatticeHom :
    IsCompleteEmbedding f ↔
      Monotone f ∧ ∃ φ : CompleteLatticeHom B C, ∀ p, φ (e p) = e' (f p) :=
  ⟨fun hf ↦ ⟨hf.monotone, hf.completeLatticeHom e e', hf.completeLatticeHom_apply_apply e e'⟩,
    fun ⟨hf, φ, h⟩ ↦ isCompleteEmbedding_of_apply_eq e e' hf φ h⟩

end Completion

end TauCeti.Forcing
