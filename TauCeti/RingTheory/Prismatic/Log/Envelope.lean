/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Log.Exactification
public import TauCeti.RingTheory.Prismatic.Envelope.Basic
public import TauCeti.RingTheory.Prismatic.Log.PrelogPrism
import TauCeti.Algebra.Ring.Hom
import TauCeti.RingTheory.Prismatic.Log.ULift

/-!
# Prelog prismatic envelopes

Let `(B, J, M)` be a `δ_log`-triple, that is a `δ_log`-ring `(B, M)` with an ideal `J`, and let
`(B, M) → (B/J, N)` be a surjection of prelog rings with `N` integral (cancellative). Its *prelog
prismatic envelope* is the universal map of `δ_log`-triples from `(B, J, M)` to a prelog prism
`(C, K, L)` with `L` integral and an exact surjection `(C, L) → (C/K, N)` compatible with
`(B/J, N)`. It exists if `(B, J, M)` lies over an orientable prelog prism (Koshikawa,
Proposition 3.6). We write `B → B/J` as a surjective ring homomorphism `π : B →+* R` with kernel
`J`, the prelog structure of `R` as `β : N →* R`, and the monoid map as `h : M →* N`.

Factorizations through the envelope are morphisms of `δ_log`-rings and need not respect the ideals
of the prelog prisms. They do if `p ∈ J + φ(J) B`, as in the existence theorems; then `K = J C`.

The ring `C/K` need not equal `B/J`. The prelog structure `N → C/K` is the composite of `β` with the
map `B/J → C/K` induced by `f : (B, M) → (C, L)`, and `(C, L) → (C/K, N)` has to be a map of prelog
rings, with a monoid homomorphism `k` satisfying `k ∘ f = h` (`TauCeti.PrelogPrism.IsExactOver`).
Unlike in the source, `M` and the monoid of the base prism need not be integral, nor `h` surjective.

* If `h` is exact and `M` is integral, the envelope is the prismatic envelope of `(B, J)` with the
  monoid `M` unchanged (`TauCeti.PrelogPrism.isEnvelope_of_isExact`).
* If `p` lies in the Jacobson radical of `B`, the envelope of `(B, J, M)` is that of its
  exactification `(B', J', M')`, where `M' = (h^gp)⁻¹(N)` and `B' = B ⊗_{ℤ[M]} ℤ[M']`
  (`TauCeti.PrelogPrism.isEnvelope_toMap_comp_toExtension`).
* In general we first replace `(B, J)` by its prismatic envelope, in which `p` does lie in the
  Jacobson radical (`TauCeti.PrelogPrism.IsEnvelope.comp_toMap`).

## Main definitions

* `TauCeti.PrelogPrism.IsExactOver`: a map of `δ_log`-rings from `(B, M)` to a prelog prism
  `(C, K, L)`, `L` integral, with an exact map `(C, L) → (C/K, N)` over `(B, M) → (R, N)`.
* `TauCeti.PrelogPrism.IsEnvelope`: the envelope, by its universal property. Its API (`of_max`,
  `lift`, `hom_ext`, `eq_lift`) is adapted from `TauCeti.Prism.IsEnvelope` in `Envelope.Basic`.

## Main results

* `TauCeti.PrelogPrism.exists_isEnvelope`: existence, if `J` contains a distinguished element.
* `TauCeti.Prism.IsOrientable.exists_prelogPrism_isEnvelope`: over an orientable prelog prism.
* `TauCeti.PrelogPrism.IsEnvelope.lift`, `TauCeti.PrelogPrism.IsEnvelope.eq_lift`: the universal
  property for maps of prelog prisms, if `p ∈ J + φ(J) B`.
* `TauCeti.PrelogPrism.IsEnvelope.exists_comp_eq_id`: two envelopes, each universal in the maximum
  of their ring universes and in that of their monoid universes, have isomorphic `δ_log`-rings; they
  are isomorphic if `p ∈ J + φ(J) B` (`TauCeti.PrelogPrism.IsEnvelope.exists_hom_comp_eq_id`).

## References

* T. Koshikawa, *Logarithmic prismatic cohomology I*, arXiv:2007.14037v3, Proposition 3.6, p. 15.
-/

public section

namespace TauCeti

open DeltaRing DeltaLogStructure DeltaLogStructure.Hom _root_.Algebra

universe u v w w' w₁ w₁'

namespace PrelogPrism

variable {p : ℕ} [Fact p.Prime] {B B₁ M M₁ N R R₁ C L : Type*} [CommRing B] [DeltaRing p B]
  [CommRing B₁] [DeltaRing p B₁] [Monoid M] [Monoid M₁] [CommMonoid N] [CommSemiring R]
  [CommSemiring R₁] [CommRing C] [DeltaRing p C] [CommMonoid L] {α : M →* B} {α₁ : M₁ →* B₁}
  {γ : L →* C} {D : DeltaLogStructure p α} {D₁ : DeltaLogStructure p α₁}

/-- Let `(π, h) : (B, M) → (R, N)` be a map to a prelog ring `β : N →* R`, and `f : (B, M) → (C, L)`
a morphism of `δ_log`-rings to a prelog prism `(C, K, L)`. A monoid homomorphism `k : L →* N` makes
`f` **exact over** `(R, N)` if `L` is integral, `k` is exact, `k ∘ f = h`, and for some ring
homomorphism `ρ : R → C/K` compatible with `f` the pair of `C → C/K` and `k` is a map of prelog
rings `(C, L) → (C/K, N)`, where `N → C/K` is `ρ ∘ β`. For surjective `π` there is at most one
such `ρ`, and `f` carries `ker π` into `K` (`TauCeti.PrelogPrism.IsExactOver.map_ker_le`). -/
structure IsExactOver (h : M →* N) (π : B →+* R) (β : N →* R) (Q : PrelogPrism p γ)
    (f : D.Hom Q.toDeltaLogStructure) (k : L →* N) : Prop where
  /-- The monoid `L` is integral. This does not follow if `N` is integral and `k` is exact. -/
  isCancelMul : IsCancelMul L
  /-- The homomorphism to `N` is exact. -/
  isExact : k.IsExact
  /-- The homomorphisms to `N` are compatible. -/
  comp_monoidHom : k.comp f.monoidHom = h
  /-- The homomorphism `k` lies over `C → C/K`, for a map `R → C/K` compatible with `f`. -/
  exists_ringHom : ∃ ρ : R →+* C ⧸ Q.ideal,
    ρ.comp π = (Ideal.Quotient.mk Q.ideal).comp f.ringHom ∧
      ∀ l, ρ (β (k l)) = Ideal.Quotient.mk Q.ideal (γ l)

/-- Let `(B, M)` be a `δ_log`-ring with a map `(π, h)` to a prelog ring `β : N →* R`, for instance
`R = B/J`. A map `ι` from `(B, M)` to a prelog prism `(C, K, L)`, exact over `(R, N)` by
`k : L →* N`, is a **prelog prismatic envelope** (Koshikawa, Proposition 3.6) if every map `f` from
`(B, M)` to a prelog prism `(T, I, P)`, `T : Type w` and `P : Type w'`, that is exact over `(R, N)`
by some `k'` factors through `ι` by exactly one `δ_log`-morphism, compatible with `k` and `k'`. -/
structure IsEnvelope (h : M →* N) (π : B →+* R) (β : N →* R) (Q : PrelogPrism p γ)
    (ι : D.Hom Q.toDeltaLogStructure) (k : L →* N) : Prop extends IsExactOver h π β Q ι k where
  /-- A map that is exact over `(R, N)` factors uniquely, by a morphism of `δ_log`-rings. -/
  existsUnique {T : Type w} {P : Type w'} [CommRing T] [DeltaRing p T] [CommMonoid P]
    {κ : P →* T} (S : PrelogPrism p κ) {f : D.Hom S.toDeltaLogStructure} {k' : P →* N}
    (hf : IsExactOver h π β S f k') :
    ∃! F : Q.toDeltaLogStructure.Hom S.toDeltaLogStructure, F.comp ι = f
  /-- The factorization is compatible with the homomorphisms to `N`. -/
  comp_monoidHom_eq {T : Type w} {P : Type w'} [CommRing T] [DeltaRing p T] [CommMonoid P]
    {κ : P →* T} (S : PrelogPrism p κ) {f : D.Hom S.toDeltaLogStructure} {k' : P →* N}
    (hf : IsExactOver h π β S f k') {F : Q.toDeltaLogStructure.Hom S.toDeltaLogStructure}
    (hF : F.comp ι = f) : k'.comp F.monoidHom = k

variable {h : M →* N} {h₁ : M₁ →* N} {π : B →+* R} {π₁ : B₁ →+* R₁} {β : N →* R} {β₁ : N →* R₁}
  {Q : PrelogPrism p γ} {k : L →* N}

namespace IsExactOver

variable {f : D.Hom Q.toDeltaLogStructure}

/-- If `h : M →* N` is surjective, so is the exact homomorphism `k : L →* N`. -/
theorem surjective (hf : IsExactOver h π β Q f k) (hh : Function.Surjective h) :
    Function.Surjective k :=
  .of_comp (g := f.monoidHom) (by rwa [← MonoidHom.coe_comp, hf.comp_monoidHom])

/-- A map that is exact over `(R, N)` is a map of `δ_log`-triples `(B, ker π, M) → (C, K, L)`. -/
theorem map_ker_le (hf : IsExactOver h π β Q f k) : (RingHom.ker π).map f.ringHom ≤ Q.ideal := by
  obtain ⟨ρ, hρ, -⟩ := hf.exists_ringHom
  rw [← Ideal.mk_ker (I := Q.ideal), Ideal.map_le_iff_le_comap, RingHom.comap_ker, ← hρ,
    ← RingHom.comap_ker]
  exact Ideal.ker_le_comap π

/-- If `p ∈ J + φ(J) B` for `J = ker π`, the ideal `K` of every prelog prism `(C, K, L)` with a map
from `(B, M)` that is exact over `(R, N)`, in particular of the envelope, is `J C`. -/
theorem ideal_eq_map (hf : IsExactOver h π β Q f k)
    (hJ : (p : B) ∈ RingHom.ker π ⊔ (RingHom.ker π).map (frobenius p B)) :
    Q.ideal = (RingHom.ker π).map f.ringHom :=
  (Prism.map_eq_ideal_of_natCast_mem_sup hJ Q.toPrism ⟨f.map_delta⟩ hf.map_ker_le).symm

/-- Exactness over `(R₁, N)` gives exactness over `(R, N)` after composition with a morphism
`j : (B, M) → (B₁, M₁)` over a map of prelog rings `(R, N) → (R₁, N)`, the identity on `N`. -/
theorem comp {g : D₁.Hom Q.toDeltaLogStructure} (hg : IsExactOver h₁ π₁ β₁ Q g k) (j : D.Hom D₁)
    (hj : h₁.comp j.monoidHom = h) {σ : R →+* R₁} (hσ : σ.comp π = π₁.comp j.ringHom)
    (hβ : ∀ n, σ (β n) = β₁ n) : IsExactOver h π β Q (g.comp j) k where
  isCancelMul := hg.isCancelMul
  isExact := hg.isExact
  comp_monoidHom := by simp [← MonoidHom.comp_assoc, hg.comp_monoidHom, hj]
  exists_ringHom := by
    obtain ⟨ρ, hρ, hρβ⟩ := hg.exists_ringHom
    exact ⟨ρ.comp σ, by simpa using RingHom.comp_intertwines hσ hρ, fun l ↦ by simp [hβ, hρβ]⟩

private theorem ulift (hf : IsExactOver h π β Q f k) :
    IsExactOver h π β (PrelogPrism.ulift.{w, w'} Q) ((toULift.{w, w'} Q).toHom.comp f)
      (k.comp ((MulEquiv.ulift : ULift.{w'} L ≃* L) : ULift.{w'} L →* L)) where
  isCancelMul := have := hf.isCancelMul; inferInstance
  isExact := hf.isExact.comp (MulEquiv.ulift : ULift.{w'} L ≃* L).isExact
  comp_monoidHom := by ext; simp [← hf.comp_monoidHom]
  exists_ringHom := by
    obtain ⟨ρ, hρ, hρβ⟩ := hf.exists_ringHom
    exact ⟨(Ideal.quotientMap _ _ (Ideal.map_le_iff_le_comap.1 (toULift Q).map_ideal_le)).comp ρ,
      by simpa using RingHom.comp_intertwines hρ (Ideal.quotientMap_comp_mk _),
      fun l ↦ by simp [hρβ]⟩

end IsExactOver

namespace IsEnvelope

/-- Let `j : (B, M) → (B₁, M₁)` be a morphism of `δ_log`-rings over a map of prelog rings
`(R, N) → (R₁, N)` that is the identity on `N`. If every map from `(B, M)` to a prelog prism that is
exact over `(R, N)` factors uniquely through `j`, by a map exact over `(R₁, N)`, then an envelope of
`(B₁, M₁)` is an envelope of `(B, M)`. -/
theorem comp {ι : D₁.Hom Q.toDeltaLogStructure} (hQ : IsEnvelope.{w, w'} h₁ π₁ β₁ Q ι k)
    (j : D.Hom D₁) (hj : h₁.comp j.monoidHom = h) {σ : R →+* R₁}
    (hσ : σ.comp π = π₁.comp j.ringHom) (hβ : ∀ n, σ (β n) = β₁ n)
    (hfac : ∀ {T : Type w} {P : Type w'} [CommRing T] [DeltaRing p T] [CommMonoid P] {κ : P →* T}
      (S : PrelogPrism p κ) {f : D.Hom S.toDeltaLogStructure} {k' : P →* N},
      IsExactOver h π β S f k' → ∃ g : D₁.Hom S.toDeltaLogStructure,
        IsExactOver h₁ π₁ β₁ S g k' ∧ ∀ g' : D₁.Hom S.toDeltaLogStructure, g'.comp j = f ↔ g' = g) :
    IsEnvelope.{w, w'} h π β Q (ι.comp j) k where
  toIsExactOver := hQ.toIsExactOver.comp j hj hσ hβ
  existsUnique S _ _ hf := by
    obtain ⟨g, hg, hgf⟩ := hfac S hf
    simpa only [← comp_assoc, hgf] using hQ.existsUnique S hg
  comp_monoidHom_eq S _ _ hf F hF := by
    obtain ⟨g, hg, hgf⟩ := hfac S hf
    exact hQ.comp_monoidHom_eq S hg ((hgf _).1 (by rw [comp_assoc, hF]))

/-- An envelope for targets with rings in the universe `max w w₁` and monoids in `max w' w₁'` is an
envelope for targets with rings in `w` and monoids in `w'`. -/
theorem of_max {ι : D.Hom Q.toDeltaLogStructure}
    (hQ : IsEnvelope.{max w w₁, max w' w₁'} h π β Q ι k) : IsEnvelope.{w, w'} h π β Q ι k where
  toIsExactOver := hQ.toIsExactOver
  existsUnique S _ _ hf := by
    obtain ⟨F, hF, hu⟩ := hQ.existsUnique _ hf.ulift.{w₁, w₁'}
    refine ⟨(ofULift S).toHom.comp F, by simp [comp_assoc, hF], fun G hG ↦ ?_⟩
    rw [← hu ((toULift S).toHom.comp G) (by simp [comp_assoc, hG]), ofULift_comp_toULift_comp]
  comp_monoidHom_eq S _ _ hf F hF := by
    rw [← hQ.comp_monoidHom_eq _ hf.ulift.{w₁, w₁'} (F := (toULift S).toHom.comp F)
      (by rw [comp_assoc, hF])]
    ext; simp

section Lift

variable {T : Type w} {P : Type w'} [CommRing T] [DeltaRing p T] [CommMonoid P] {κ : P →* T}
  {S : PrelogPrism p κ} {ι : D.Hom Q.toDeltaLogStructure} {f : D.Hom S.toDeltaLogStructure}
  {k' : P →* N} (hQ : IsEnvelope.{w, w'} h π β Q ι k)
  (hJ : (p : B) ∈ RingHom.ker π ⊔ (RingHom.ker π).map (frobenius p B))
  (hf : IsExactOver h π β S f k')

/-- **The universal property of the prelog prismatic envelope**, for maps of prelog prisms: if
`p ∈ J + φ(J) B` for `J = ker π`, for instance if `J` contains the ideal of a prism over which `B`
lies (`TauCeti.Prism.natCast_mem_sup_of_map_le`), the map of prelog prisms from the envelope to
`(T, I, P)` through which a map `f : (B, M) → (T, P)` that is exact over `(R, N)` factors. -/
noncomputable def lift : Hom Q S where
  toHom := (hQ.existsUnique S hf).choose
  map_ideal_le := by
    rw [hQ.ideal_eq_map hJ, Ideal.map_map, ← comp_ringHom, (hQ.existsUnique S hf).choose_spec.1]
    exact hf.map_ker_le

/-- The map given by the universal property restricts to `f`. -/
@[simp]
theorem lift_comp : (hQ.lift hJ hf).toHom.comp ι = f :=
  (hQ.existsUnique S hf).choose_spec.1

/-- The map given by the universal property is compatible with the homomorphisms to `N`. -/
@[simp]
theorem comp_lift_monoidHom : k'.comp (hQ.lift hJ hf).monoidHom = k :=
  hQ.comp_monoidHom_eq S hf (hQ.lift_comp hJ hf)

@[simp]
theorem lift_ringHom_comp : (hQ.lift hJ hf).ringHom.comp ι.ringHom = f.ringHom := by
  rw [← comp_ringHom, lift_comp]

@[simp]
theorem lift_monoidHom_comp : (hQ.lift hJ hf).monoidHom.comp ι.monoidHom = f.monoidHom := by
  rw [← DeltaLogStructure.Hom.comp_monoidHom, lift_comp]

@[simp]
theorem lift_ringHom_comp_apply (b : B) : (hQ.lift hJ hf).ringHom (ι.ringHom b) = f.ringHom b :=
  congr($(hQ.lift_ringHom_comp hJ hf) b)

@[simp]
theorem lift_monoidHom_comp_apply (m : M) :
    (hQ.lift hJ hf).monoidHom (ι.monoidHom m) = f.monoidHom m :=
  congr($(hQ.lift_monoidHom_comp hJ hf) m)

@[simp]
theorem apply_lift_monoidHom (l : L) : k' ((hQ.lift hJ hf).monoidHom l) = k l := by
  rw [← MonoidHom.comp_apply, comp_lift_monoidHom]

include hQ in
/-- Two maps of prelog prisms out of the envelope are equal if they restrict to the same map from
`(B, M)` and this map is exact over `(R, N)`. -/
theorem hom_ext {F G : Hom Q S} (hF : IsExactOver h π β S (F.toHom.comp ι) k')
    (e : F.toHom.comp ι = G.toHom.comp ι) : F = G := by
  have hFG := (hQ.existsUnique S hF).unique rfl e.symm
  exact Hom.ext congr($(hFG).ringHom) congr($(hFG).monoidHom)

/-- The map given by the universal property is the only one restricting to `f`. -/
theorem eq_lift {F : Hom Q S} (hF : F.toHom.comp ι = f) : F = hQ.lift hJ hf :=
  hQ.hom_ext (by rwa [hF]) (by rw [hF, lift_comp])

end Lift

section Uniqueness

variable {C : Type w} {C' : Type w₁} {L : Type w'} {L' : Type w₁'} [CommRing C] [DeltaRing p C]
  [CommRing C'] [DeltaRing p C'] [CommMonoid L] [CommMonoid L'] {γ : L →* C} {γ' : L' →* C'}
  {Q : PrelogPrism p γ} {Q' : PrelogPrism p γ'} {ι : D.Hom Q.toDeltaLogStructure}
  {ι' : D.Hom Q'.toDeltaLogStructure} {k : L →* N} {k' : L' →* N}
  (hQ : IsEnvelope.{max w w₁, max w' w₁'} h π β Q ι k)
  (hQ' : IsEnvelope.{max w w₁, max w' w₁'} h π β Q' ι' k')
include hQ hQ'

/-- **Uniqueness of the `δ_log`-ring of a prelog prismatic envelope**: the `δ_log`-rings underlying
two envelopes of `(B, M)`, each universal for targets in the larger of the universes of both, are
isomorphic under `(B, M)`. The isomorphism need not identify the ideals of the prelog prisms. -/
theorem exists_comp_eq_id :
    ∃ (F : Q.toDeltaLogStructure.Hom Q'.toDeltaLogStructure)
      (G : Q'.toDeltaLogStructure.Hom Q.toDeltaLogStructure),
      F.comp ι = ι' ∧ G.comp ι' = ι ∧ G.comp F = .id _ ∧ F.comp G = .id _ := by
  obtain ⟨F, hF, -⟩ := hQ.of_max.{w₁, w₁', w, w'}.existsUnique Q' hQ'.toIsExactOver
  obtain ⟨G, hG, -⟩ := hQ'.of_max.{w, w', w₁, w₁'}.existsUnique Q hQ.toIsExactOver
  refine ⟨F, G, hF, hG,
    (hQ.of_max.{w, w', w₁, w₁'}.existsUnique Q hQ.toIsExactOver).unique ?_ (by simp),
    (hQ'.of_max.{w₁, w₁', w, w'}.existsUnique Q' hQ'.toIsExactOver).unique ?_ (by simp)⟩ <;>
  simp only [comp_assoc, hF, hG]

/-- **Uniqueness of prelog prismatic envelopes**: if `p ∈ J + φ(J) B` for `J = ker π`, the
isomorphism of `TauCeti.PrelogPrism.IsEnvelope.exists_comp_eq_id` is one of prelog prisms. -/
theorem exists_hom_comp_eq_id
    (hJ : (p : B) ∈ RingHom.ker π ⊔ (RingHom.ker π).map (frobenius p B)) :
    ∃ (F : Hom Q Q') (G : Hom Q' Q),
      F.toHom.comp ι = ι' ∧ G.toHom.comp ι' = ι ∧ G.comp F = .id Q ∧ F.comp G = .id Q' := by
  obtain ⟨F, G, hF, hG, hGF, hFG⟩ := hQ.exists_comp_eq_id hQ'
  refine ⟨⟨F, ?_⟩, ⟨G, ?_⟩, hF, hG, ?_, ?_⟩
  · rw [hQ.ideal_eq_map hJ, Ideal.map_map, ← comp_ringHom, hF]; exact hQ'.map_ker_le
  · rw [hQ'.ideal_eq_map hJ, Ideal.map_map, ← comp_ringHom, hG]; exact hQ.map_ker_le
  all_goals ext1 <;> simp only [Hom.comp_toHom, Hom.id_toHom, hGF, hFG]

end Uniqueness

/-- **The envelope through the prismatic envelope of the ring.** Let `π : B → R` be surjective with
`p ∈ J + φ(J) B` for `J = ker π`, let the prism `(C₀, K₀)` be a prismatic envelope of `(B, J)`, and
let `ρ₀ : R → C₀/K₀` be the induced map. A prelog prismatic envelope of `(C₀, M) → (C₀/K₀, N)`, with
the prelog structure `ρ₀ ∘ β` on `C₀/K₀`, is one of `(B, M) → (R, N)`. -/
theorem comp_toMap {C₀ : Type*} [CommRing C₀] [DeltaRing p C₀] [Algebra B C₀] {P₀ : Prism p C₀}
    (hP : Prism.IsEnvelope.{_, _, w} (RingHom.ker π) P₀)
    {ι : (D.map (algebraMap B C₀) hP.isDeltaMap.map_delta).Hom Q.toDeltaLogStructure}
    {ρ₀ : R →+* C₀ ⧸ P₀.ideal}
    (hQ : IsEnvelope.{w, w'} h (Ideal.Quotient.mk P₀.ideal)
      ((ρ₀ : R →* C₀ ⧸ P₀.ideal).comp β) Q ι k)
    (hρ₀ : ρ₀.comp π = (Ideal.Quotient.mk P₀.ideal).comp (algebraMap B C₀))
    (hπ : Function.Surjective π)
    (hJ : (p : B) ∈ RingHom.ker π ⊔ (RingHom.ker π).map (frobenius p B)) :
    IsEnvelope.{w, w'} h π β Q (ι.comp (D.toMap (algebraMap B C₀) hP.isDeltaMap.map_delta)) k := by
  refine hQ.comp _ (σ := ρ₀) (by simp) (by simp [hρ₀]) (fun _ ↦ by simp) fun S f k' hf ↦ ?_
  have hfd : IsDeltaMap p f.ringHom := ⟨f.map_delta⟩
  let g := hP.lift (R := S.toPrism) hJ f.ringHom hfd hf.map_ker_le
  have hg : g.toRingHom.comp (algebraMap B C₀) = f.ringHom := hP.lift_comp_algebraMap hJ _ hfd _
  refine ⟨mapLift _ f g.toRingHom g.isDeltaMap.map_delta hg,
    ⟨hf.isCancelMul, hf.isExact, by simpa using hf.comp_monoidHom, ?_⟩, fun F ↦ ?_⟩
  · -- `ρ : R → T/I` factors as the composite of `ρ₀` with the map `C₀/K₀ → T/I` induced by `g`.
    obtain ⟨ρ, hρ, hρβ⟩ := hf.exists_ringHom
    have hgS : P₀.ideal ≤ S.ideal.comap g.toRingHom := Ideal.map_le_iff_le_comap.1 g.map_ideal_le
    refine ⟨Ideal.quotientMap _ g.toRingHom hgS, by simp [Ideal.quotientMap_comp_mk], fun l ↦ ?_⟩
    have hcomp : (Ideal.quotientMap _ g.toRingHom hgS).comp ρ₀ = ρ := by
      rw [← RingHom.cancel_right hπ, hρ, ← hg]
      exact RingHom.comp_intertwines hρ₀ (Ideal.quotientMap_comp_mk hgS)
    simp [← hρβ, ← hcomp]
  · refine ⟨fun hF ↦ eq_mapLift _ f _ _ _ hF ?_, fun hF ↦ by simp [hF]⟩
    exact (hP.existsUnique S.toPrism hfd hf.map_ker_le).unique
      ⟨⟨F.map_delta⟩, by simp [← hF]⟩ ⟨g.isDeltaMap, hg⟩

end IsEnvelope

variable {B : Type u} {M : Type v} [CommRing B] [DeltaRing p B] [CommMonoid M] {α : M →* B}
  {D : DeltaLogStructure p α} {h : M →* N} {π : B →+* R}

/-- **The envelope of an exact surjection** (Koshikawa, Proposition 3.6). Let
`(π, h) : (B, M) → (R, N)` be a map of prelog rings with `M` integral, `π` surjective and `h` exact.
If the prism `(C, K)` is a prismatic envelope of `(B, ker π)`, then `(C, K, M)`, with the prelog
structure `M → B → C`, is a prelog prismatic envelope of `(B, M) → (R, N)`. -/
theorem isEnvelope_of_isExact [IsCancelMul M] [Algebra B C] {Q : Prism p C}
    (hQ : Prism.IsEnvelope.{_, _, w} (RingHom.ker π) Q) (hπ : Function.Surjective π)
    (hh : h.IsExact) (hβ : ∀ m, β (h m) = π (α m)) :
    IsEnvelope.{w, w'} h π β
      (⟨D.map (algebraMap B C) hQ.isDeltaMap.map_delta, Q⟩ : PrelogPrism p _)
      (D.toMap (algebraMap B C) hQ.isDeltaMap.map_delta) h where
  toIsExactOver := by
    let : CommRing R := π.commSemiringToCommRing
    have hρ := π.liftOfSurjective_comp hπ ⟨(Ideal.Quotient.mk Q.ideal).comp (algebraMap B C), by
      rw [← RingHom.comap_ker, Ideal.mk_ker]; exact Ideal.map_le_iff_le_comap.1 hQ.map_le⟩
    exact ⟨inferInstance, hh, by simp, _, hρ.trans (by simp), fun m ↦ by
      rw [hβ, ← RingHom.comp_apply, hρ]; simp⟩
  existsUnique S f _ hf := by
    obtain ⟨g, ⟨hg, hgf⟩, hu⟩ := hQ.existsUnique S.toPrism ⟨f.map_delta⟩ hf.map_ker_le
    exact ⟨_, mapLift_comp_toMap _ f g hg.map_delta hgf, fun F hF ↦
      eq_mapLift _ f g _ _ hF (hu _ ⟨⟨F.map_delta⟩, by simp [← hF]⟩)⟩
  comp_monoidHom_eq _ _ _ hf _ hF := by simp [← hf.comp_monoidHom, ← hF]

/-- A prelog prism `(A, I, M)`, `M` integral, is the envelope of `(A, M) → (A/I, N)` for `h` exact
and a prelog structure `β : N →* A/I` with `β ∘ h = (A → A/I) ∘ α`, for example for `h = id`. -/
theorem isEnvelope_self {A : Type*} [CommRing A] [DeltaRing p A] {α : M →* A} [IsCancelMul M]
    (P : PrelogPrism p α) (hh : h.IsExact) {β : N →* A ⧸ P.ideal}
    (hβ : ∀ m, β (h m) = Ideal.Quotient.mk P.ideal (α m)) :
    IsEnvelope.{w, w'} h (Ideal.Quotient.mk P.ideal) β P (.id P.toDeltaLogStructure) h := by
  have hE := isEnvelope_of_isExact.{_, _, w, w'} (D := P.toDeltaLogStructure) (Q := P.toPrism)
    (by simpa only [Ideal.mk_ker] using Prism.isEnvelope_self P.toPrism)
    Ideal.Quotient.mk_surjective hh hβ
  exact congr_arg (fun E : Σ E, P.toDeltaLogStructure.Hom E ↦
    IsEnvelope h _ β ⟨E.1, P.toPrism⟩ E.2 h) (P.sigma_mk_toMap_id _) |>.mp hE

/-- **The envelope through the exactification** (Koshikawa, Proposition 3.6). Let
`(π, h) : (B, M) → (R, N)` be a map of prelog rings with `N` integral and `p` in the Jacobson
radical of `B`, and let `(B', M')` be its exactification, with `M' = (h^gp)⁻¹(N)` and
`B' = B ⊗_{ℤ[M]} ℤ[M']`. If `B' → R` is surjective, for instance if `π` is, and the prism `(C, K)`
is a prismatic envelope of `(B', ker (B' → R))`, then `(C, K, M')` is a prelog prismatic envelope of
`(B, M) → (R, N)`. -/
theorem isEnvelope_toMap_comp_toExtension [IsCancelMul N] {hp : (p : B) ∈ Ring.jacobson B}
    {hβ : ∀ m, β (h m) = π (α m)}
    (hπ : Function.Surjective (PrelogPushout.exactificationMap h π hβ)) :
    letI := D.extensionDeltaRing hp h.of_mem_exactification
    ∀ [Algebra (PrelogPushout α (GrothendieckGroup.of.codRestrict _ h.of_mem_exactification)) C]
      {Q : Prism p C} (hQ : Prism.IsEnvelope.{_, _, w}
        (RingHom.ker (PrelogPushout.exactificationMap h π hβ)) Q),
      IsEnvelope.{w, w'} h π β
        (⟨(D.extension hp h.of_mem_exactification).map (algebraMap _ C) hQ.isDeltaMap.map_delta,
          Q⟩ : PrelogPrism p _)
        (((D.extension hp h.of_mem_exactification).toMap (algebraMap _ C)
          hQ.isDeltaMap.map_delta).comp (D.toExtension hp h.of_mem_exactification))
        h.exactificationHom := by
  let := D.extensionDeltaRing hp h.of_mem_exactification
  intro _ Q hQ
  refine (isEnvelope_of_isExact hQ hπ h.isExact_exactificationHom
    fun x ↦ (PrelogPushout.exactificationMap_of h π hβ x).symm).comp _ (σ := RingHom.id R)
    (by rw [toExtension_monoidHom, h.exactificationHom_comp_codRestrict])
    (by rw [RingHom.id_comp, toExtension_ringHom, PrelogPushout.exactificationMap_comp_algebraMap])
    (fun _ ↦ RingHom.id_apply _) fun S f k' hf ↦ ?_
  have := hf.isCancelMul
  refine ⟨exactificationLift hp hf.isExact f hf.comp_monoidHom, ⟨hf.isCancelMul, hf.isExact,
    comp_exactificationLift_monoidHom _ _ _, ?_⟩, fun g ↦ ⟨eq_exactificationLift _ _ _ g,
      fun hg ↦ by rw [hg, exactificationLift_comp_toExtension]⟩⟩
  obtain ⟨ρ, hρ, hρβ⟩ := hf.exists_ringHom
  exact ⟨ρ, (PrelogPushout.comp_exactificationMap h π hβ ρ).trans
    (comp_exactificationLift_ringHom hf.isExact f _ _ hρ.symm hρβ).symm, hρβ⟩

/-- **Existence of prelog prismatic envelopes** (Koshikawa, Proposition 3.6). Let
`(π, h) : (B, M) → (R, N)` be a map of prelog rings from a `δ_log`-ring, with `N` integral and `π`
surjective with kernel containing a distinguished element. It has a prelog prismatic envelope. -/
theorem exists_isEnvelope [IsCancelMul N] (hπ : Function.Surjective π)
    (hβ : ∀ m, β (h m) = π (α m)) {d : B} (hd : IsDistinguished p d) (hdJ : d ∈ RingHom.ker π) :
    ∃ (C : Type max u v) (_ : CommRing C) (_ : DeltaRing p C) (L : Type v) (_ : CommMonoid L)
      (γ : L →* C) (Q : PrelogPrism p γ) (ι : D.Hom Q.toDeltaLogStructure) (k : L →* N),
      IsEnvelope.{w, w'} h π β Q ι k := by
  let : CommRing R := π.commSemiringToCommRing
  -- The prismatic envelope `(C₀, K₀)` of `(B, ker π)`, with the prelog structure `N → C₀/K₀`.
  have hP := Prism.isEnvelope_envelope.{u, w} hd hdJ
  let P₀ := Prism.envelope hd (RingHom.ker π)
  let ρ₀ := π.liftOfSurjective hπ ⟨(Ideal.Quotient.mk P₀.ideal).comp (algebraMap B _), by
    rw [← RingHom.comap_ker, Ideal.mk_ker]; exact Ideal.map_le_iff_le_comap.1 hP.map_le⟩
  have hρ₀ : ρ₀.comp π = (Ideal.Quotient.mk P₀.ideal).comp _ := π.liftOfSurjective_comp hπ _
  let D₀ := D.map _ hP.isDeltaMap.map_delta
  have hβ₀ m : (ρ₀ : R →* _).comp β (h m) = Ideal.Quotient.mk P₀.ideal (algebraMap B _ (α m)) := by
    simpa [hβ] using congr($hρ₀ (α m))
  -- The exactification of `(C₀, M) → (C₀/K₀, N)`, and its prismatic envelope.
  let := D₀.extensionDeltaRing P₀.natCast_mem_jacobson h.of_mem_exactification
  have hd₁ := (hd.map hP.isDeltaMap).map
    (D₀.isDeltaMap_algebraMap_extensionDeltaRing P₀.natCast_mem_jacobson h.of_mem_exactification)
  have hQ := Prism.isEnvelope_envelope.{_, w} hd₁
    (J := RingHom.ker (PrelogPushout.exactificationMap h (Ideal.Quotient.mk P₀.ideal) hβ₀)) <| by
      rw [RingHom.mem_ker, PrelogPushout.exactificationMap_algebraMap]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (hP.map_le (Ideal.mem_map_of_mem _ hdJ))
  exact ⟨_, _, _, _, _, _, _, _, _, (isEnvelope_toMap_comp_toExtension
    (PrelogPushout.exactificationMap_surjective _ _ _ Ideal.Quotient.mk_surjective) hQ).comp_toMap
      hP hρ₀ hπ (hd.natCast_mem_sup_map_frobenius hdJ)⟩

/-- **Prelog prismatic envelopes over an orientable prelog prism** (Koshikawa, Proposition 3.6).
Let `(A, I, M_A)` be an orientable prelog prism, `a : (A, M_A) → (B, M)` a morphism of
`δ_log`-rings, and `(π, h) : (B, M) → (R, N)` a map of prelog rings with `N` integral and `π`
surjective with kernel containing `I B`. Then `(B, M) → (R, N)` has a prelog prismatic envelope
`ι : (B, M) → (C, K, L)`, and `ι ∘ a` is a map of prelog prisms, so `K = I C`. -/
theorem _root_.TauCeti.Prism.IsOrientable.exists_prelogPrism_isEnvelope {A M_A : Type*}
    [CommRing A] [DeltaRing p A] [Monoid M_A] {αA : M_A →* A} [IsCancelMul N]
    {P : PrelogPrism p αA} (hP : P.IsOrientable) (a : P.toDeltaLogStructure.Hom D)
    (hπ : Function.Surjective π) (hβ : ∀ m, β (h m) = π (α m))
    (ha : P.ideal.map a.ringHom ≤ RingHom.ker π) :
    ∃ (C : Type max u v) (_ : CommRing C) (_ : DeltaRing p C) (L : Type v) (_ : CommMonoid L)
      (γ : L →* C) (Q : PrelogPrism p γ) (ι : D.Hom Q.toDeltaLogStructure) (k : L →* N),
      IsEnvelope.{w, w'} h π β Q ι k ∧ ∃ j : Hom P Q, j.toHom = ι.comp a := by
  obtain ⟨d⟩ := hP.nonempty_orientation
  obtain ⟨C, _, _, L, _, γ, Q, ι, k, hQ⟩ := exists_isEnvelope.{u, v, w, w'} (D := D) hπ hβ
    (d.isDistinguished.map ⟨a.map_delta⟩) (ha (Ideal.mem_map_of_mem _ d.gen_mem))
  refine ⟨C, _, _, L, _, γ, Q, ι, k, hQ, ⟨ι.comp a, ?_⟩, rfl⟩
  rw [DeltaLogStructure.Hom.comp_ringHom, ← Ideal.map_map]
  exact (Ideal.map_mono ha).trans hQ.map_ker_le

end PrelogPrism

end TauCeti
