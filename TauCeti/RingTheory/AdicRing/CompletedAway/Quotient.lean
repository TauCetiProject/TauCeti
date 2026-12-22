/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicRing.CompletedAway.Map
public import TauCeti.RingTheory.AdicRing.Quotient

/-!
# Completed localisations of quotients

For a noetherian adic ring `A`, an ideal `𝔞` and the quotient `A ⧸ 𝔞` with its quotient topology,
the map `A_{f} → (A ⧸ 𝔞)_{f}` induced by the quotient map (`TauCeti.AdicRing.CompletedAway.map`)
is surjective with kernel `𝔞 A_{f}`: completed localisation commutes with passing to a quotient.
The quotient `A_{f} ⧸ 𝔞 A_{f}` of the noetherian complete ring `A_{f}` is again complete, so it has
the universal property of `(A ⧸ 𝔞)_{f}`. Hence the closed formal subscheme `Spf (A ⧸ 𝔞)` of
`Spf A` is cut out on each basic open set `D(f)` by `𝔞`.

## Main results

* `TauCeti.AdicRing.CompletedAway.map_quotientMk_surjective`: `A_{f} → (A ⧸ 𝔞)_{f}` is surjective.
* `TauCeti.AdicRing.CompletedAway.ker_map_quotientMk`: its kernel is `𝔞 A_{f}`.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. 0, (7.3.5),
  (7.6.13) and (7.6.15), and Ch. I, (10.14.1).
-/

public section

namespace TauCeti.AdicRing.CompletedAway

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]

section Quotient

variable (𝔞 : Ideal A) (f : A)

/-- The ideal `𝔞 A_{f}` of the completed localisation. -/
local notation "𝔞'" => 𝔞.map (algebraMap A (CompletedAway A f))

/-- The quotient `A_{f} ⧸ 𝔞 A_{f}`, with its quotient topology and the induced additive
uniformity: a complete Hausdorff linearly topologised ring, since `A_{f}` is noetherian. -/
private noncomputable abbrev quotientUniformSpace : UniformSpace (CompletedAway A f ⧸ 𝔞') :=
  IsTopologicalAddGroup.rightUniformSpace _

attribute [local instance] quotientUniformSpace

private instance : IsUniformAddGroup (CompletedAway A f ⧸ 𝔞') :=
  isUniformAddGroup_of_addCommGroup

/-- The map `A ⧸ 𝔞 → A_{f} ⧸ 𝔞 A_{f}` induced by `A → A_{f}`. -/
private noncomputable def quotientToQuotient : A ⧸ 𝔞 →+* CompletedAway A f ⧸ 𝔞' :=
  Ideal.quotientMap _ (algebraMap A (CompletedAway A f)) Ideal.le_comap_map

private theorem quotientToQuotient_mk (a : A) :
    quotientToQuotient 𝔞 f (Ideal.Quotient.mk 𝔞 a) =
      Ideal.Quotient.mk 𝔞' (algebraMap A (CompletedAway A f) a) :=
  Ideal.quotientMap_mk

private theorem continuous_quotientToQuotient : Continuous (quotientToQuotient 𝔞 f) := by
  refine (QuotientRing.isOpenQuotientMap_mk 𝔞).isQuotientMap.continuous_iff.mpr ?_
  have : quotientToQuotient 𝔞 f ∘ Ideal.Quotient.mk 𝔞 =
      Ideal.Quotient.mk 𝔞' ∘ algebraMap A (CompletedAway A f) :=
    funext (quotientToQuotient_mk 𝔞 f)
  rw [this]
  exact (QuotientRing.isOpenQuotientMap_mk _).continuous.comp (continuous_algebraMap A f)

variable [IsNoetherianRing A]

/-- The inverse `(A ⧸ 𝔞)_{f} → A_{f} ⧸ 𝔞 A_{f}`, from the universal property of `(A ⧸ 𝔞)_{f}`. -/
private noncomputable def inverse :
    CompletedAway (A ⧸ 𝔞) (Ideal.Quotient.mk 𝔞 f) →+* CompletedAway A f ⧸ 𝔞' :=
  lift (quotientToQuotient 𝔞 f) (continuous_quotientToQuotient 𝔞 f) <| by
    rw [quotientToQuotient_mk]
    exact (isUnit_algebraMap_self A f).map _

/-- The map `A_{f} ⧸ 𝔞 A_{f} → (A ⧸ 𝔞)_{f}` induced by `map (Ideal.Quotient.mk 𝔞)`. -/
private noncomputable def forward :
    CompletedAway A f ⧸ 𝔞' →+* CompletedAway (A ⧸ 𝔞) (Ideal.Quotient.mk 𝔞 f) :=
  Ideal.Quotient.lift _ (map _ (QuotientRing.isOpenQuotientMap_mk 𝔞).continuous f) <| by
    refine fun x hx ↦ (Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_ :
      𝔞' ≤ RingHom.ker (map _ (QuotientRing.isOpenQuotientMap_mk 𝔞).continuous f)) hx
    rw [Ideal.mem_comap, RingHom.mem_ker, map_algebraMap, Ideal.Quotient.eq_zero_iff_mem.mpr ha,
      map_zero]

private theorem forward_mk (x : CompletedAway A f) :
    forward 𝔞 f (Ideal.Quotient.mk 𝔞' x) =
      map _ (QuotientRing.isOpenQuotientMap_mk 𝔞).continuous f x :=
  Ideal.Quotient.lift_mk _ _ _

private theorem inverse_comp_map :
    (inverse 𝔞 f).comp (map _ (QuotientRing.isOpenQuotientMap_mk 𝔞).continuous f) =
      Ideal.Quotient.mk 𝔞' := by
  refine ringHom_ext A f ((continuous_lift _ _ _).comp (continuous_map _ _ f))
    (QuotientRing.isOpenQuotientMap_mk _).continuous (RingHom.ext fun a ↦ ?_)
  simp [inverse, quotientToQuotient_mk]

private theorem forward_comp_inverse :
    (forward 𝔞 f).comp (inverse 𝔞 f) = RingHom.id _ := by
  have hforward : Continuous (forward 𝔞 f) := by
    refine (QuotientRing.isOpenQuotientMap_mk 𝔞').isQuotientMap.continuous_iff.mpr ?_
    have : forward 𝔞 f ∘ Ideal.Quotient.mk 𝔞' =
        map _ (QuotientRing.isOpenQuotientMap_mk 𝔞).continuous f :=
      funext (forward_mk 𝔞 f)
    rw [this]
    exact continuous_map _ _ f
  refine ringHom_ext (A ⧸ 𝔞) _ (hforward.comp (continuous_lift _ _ _)) continuous_id
    (RingHom.ext fun b ↦ ?_)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  -- Keep `Ideal.Quotient.mk 𝔞' (algebraMap _ _ a)` unfolded so that `forward_mk` applies.
  simp [inverse, quotientToQuotient_mk, forward_mk, -Ideal.Quotient.mk_algebraMap]

/-- **Completed localisation commutes with quotients.** For a noetherian adic ring `A` and an ideal
`𝔞`, the map `A_{f} → (A ⧸ 𝔞)_{f}` is surjective. -/
theorem map_quotientMk_surjective :
    Function.Surjective (map _ (QuotientRing.isOpenQuotientMap_mk 𝔞).continuous f) := by
  intro y
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (inverse 𝔞 f y)
  refine ⟨x, ?_⟩
  rw [← forward_mk, hx]
  exact congr($(forward_comp_inverse 𝔞 f) y)

/-- **Completed localisation commutes with quotients.** For a noetherian adic ring `A` and an ideal
`𝔞`, the kernel of the map `A_{f} → (A ⧸ 𝔞)_{f}` is `𝔞 A_{f}`. -/
theorem ker_map_quotientMk :
    RingHom.ker (map _ (QuotientRing.isOpenQuotientMap_mk 𝔞).continuous f) = 𝔞' := by
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← congr($(inverse_comp_map 𝔞 f) x),
      RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
  · rw [RingHom.mem_ker, ← forward_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

end Quotient

end TauCeti.AdicRing.CompletedAway
