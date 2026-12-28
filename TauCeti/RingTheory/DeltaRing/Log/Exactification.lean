/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.MonoidLocalization.Exactification
public import TauCeti.RingTheory.DeltaRing.Log.Extension

/-!
# The exactification of a `δ_log`-ring over a map of prelog rings

Let `(A, α : M →* A, δ_log)` be a `δ_log`-ring with `p` in the Jacobson radical of `A`, and let
`(π, h) : (A, M) → (R, N)` be a map of prelog rings to a prelog ring `β : N →* R` with `N`
cancellative: a ring homomorphism `π : A →+* R` and a monoid homomorphism `h : M →* N` with
`β ∘ h = π ∘ α`. In the main case `R = A/I` and `(π, h)` is surjective. Its **exactification**
(Koshikawa, Construction 2.17) is the `δ_log`-ring `(A', M')` where

* `M' = (h^gp)⁻¹(N) ⊆ M^gp` is the exactification of `h` (`MonoidHom.exactification`), with the
  exact homomorphism `h' : M' →* N` (`MonoidHom.exactificationHom`);
* `A' = A ⊗_{ℤ[M]} ℤ[M']` (`TauCeti.PrelogPushout`) carries the unique `δ`-structure extending the
  `δ_log`-structure along `M ⊆ M' ⊆ M^gp` (`TauCeti.DeltaLogStructure.extension`).

The prelog map `(A, M) → (R, N)` factors through the map
`(A', M') → (R, N)` given by `π` and `β ∘ h'` (`TauCeti.PrelogPushout.exactificationMap`), whose
monoid part `h'` is exact; it is surjective when `π` is, and then `h'` identifies `M'/M'^×` with
`N/N^×` when `h` is surjective (`MonoidHom.associatesMap_exactificationHom_bijective`). The
exactified `δ_log`-triple is `(A', I', M')` with `I'` the kernel of `A' → R`, and
`(A, ker π, M) → (A', I', M')` is a map of `δ_log`-triples.

The exactification is universal among `δ_log`-rings over `(A, M)` mapping exactly to `(R, N)`: a
morphism of `δ_log`-rings `f : (A, M) → (B, L)`, with `L` cancellative, together with a map of
prelog rings `(ψ, k) : (B, L) → (R, N)` with `k` exact and `k ∘ f = h`, factors uniquely through
`(A, M) → (A', M')` (`TauCeti.DeltaLogStructure.exactificationLift`,
`TauCeti.DeltaLogStructure.eq_exactificationLift`). The factorization is compatible with the maps
to `(R, N)`, and so carries `I'` into the kernel of `ψ`.

## Main definitions

* `TauCeti.PrelogPushout.exactificationMap`: the map `A' → R` of the exactification.
* `TauCeti.DeltaLogStructure.exactificationLift`: the factorization of a morphism of
  `δ_log`-rings over an exact map to `(R, N)` through the exactification.

## Main statements

* `TauCeti.PrelogPushout.exactificationMap_surjective`: `A' → R` is surjective if `π` is.
* `TauCeti.PrelogPushout.comp_exactificationMap`: `A' → R` is compatible with ring homomorphisms out
  of `R`.
* `TauCeti.PrelogPushout.map_ker_le_ker_exactificationMap`: `(A, ker π, M) → (A', I', M')`
  respects the ideals.
* `TauCeti.DeltaLogStructure.exactificationLift_comp_toExtension`,
  `TauCeti.DeltaLogStructure.eq_exactificationLift`: the universal property.
* `TauCeti.DeltaLogStructure.comp_exactificationLift_ringHom`,
  `TauCeti.DeltaLogStructure.comp_exactificationLift_monoidHom`: the factorization is a map over
  `(R, N)`.

## References

* T. Koshikawa, *Logarithmic prismatic cohomology I*, §2, Construction 2.17 and Remark 2.18.
* K. Kato, *Logarithmic structures of Fontaine–Illusie*, Proposition 4.10.
-/

public section

namespace TauCeti

open Algebra

namespace PrelogPushout

variable {A M N R : Type*} [CommRing A] [CommMonoid M] [CommMonoid N] [IsCancelMul N]
  [CommSemiring R] {α : M →* A} (h : M →* N) (π : A →+* R) {β : N →* R}
  (hβ : ∀ m, β (h m) = π (α m))

/-- The map `A' → R` of the exactification of a map of prelog rings `(π, h) : (A, M) → (R, N)`,
from `A' = A ⊗_{ℤ[M]} ℤ[M']` for the exactification `M' = (h^gp)⁻¹(N)` of `h`: it is `π` on `A`
and `β ∘ h'` on `M'`, for the exact homomorphism `h' : M' →* N` (Koshikawa, Construction 2.17). Its
kernel is the ideal `I'` of the exactified `δ_log`-triple. -/
noncomputable def exactificationMap :
    PrelogPushout α (GrothendieckGroup.of.codRestrict h.exactification h.of_mem_exactification)
      →+* R :=
  lift π (β.comp h.exactificationHom) fun m => by
    rw [MonoidHom.comp_apply, MonoidHom.codRestrict_apply, h.exactificationHom_of, hβ]

@[simp]
theorem exactificationMap_algebraMap (a : A) :
    exactificationMap h π hβ (algebraMap A _ a) = π a :=
  lift_algebraMap _ _ _ a

@[simp]
theorem exactificationMap_of (x : h.exactification) :
    exactificationMap h π hβ (of α _ x) = β (h.exactificationHom x) :=
  lift_of _ _ _ x

theorem exactificationMap_comp_algebraMap :
    (exactificationMap h π hβ).comp (algebraMap A _) = π :=
  lift_comp_algebraMap _ _ _

/-- For a ring homomorphism `ρ : R → S`, the composite of the map `A' → R` of the exactification
with `ρ` is the map `A' → S` for `ρ ∘ π` and `ρ ∘ β`. -/
theorem comp_exactificationMap {S : Type*} [CommSemiring S] (ρ : R →+* S) :
    ρ.comp (exactificationMap h π hβ) =
      exactificationMap h (ρ.comp π) (β := (ρ : R →* S).comp β) fun m => by simp [hβ] := by
  simp only [exactificationMap, comp_lift, MonoidHom.comp_assoc]

/-- The map `A' → R` of the exactification is surjective when `π` is. -/
theorem exactificationMap_surjective (hπ : Function.Surjective π) :
    Function.Surjective (exactificationMap h π hβ) := fun r => by
  obtain ⟨a, rfl⟩ := hπ r
  exact ⟨algebraMap A _ a, exactificationMap_algebraMap h π hβ a⟩

/-- The structure map `A → A'` carries the kernel of `π` into the kernel `I'` of `A' → R`, so that
`(A, ker π, M) → (A', I', M')` is a map of `δ_log`-triples. -/
theorem map_ker_le_ker_exactificationMap :
    (RingHom.ker π).map (algebraMap A _) ≤ RingHom.ker (exactificationMap h π hβ) := by
  rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker, exactificationMap_comp_algebraMap]

end PrelogPushout

namespace DeltaLogStructure

variable {p : ℕ} [Fact p.Prime] {A M N : Type*} [CommRing A] [DeltaRing p A] [CommMonoid M]
  [CommMonoid N] {α : M →* A} {D : DeltaLogStructure p α} {hp : (p : A) ∈ Ring.jacobson A}
  {h : M →* N}
  {B L : Type*} [CommRing B] [DeltaRing p B] [CommMonoid L] [IsCancelMul L] {γ : L →* B}
  {E : DeltaLogStructure p γ} {k : L →* N} (hk : k.IsExact)

variable (hp) in
/-- **The universal property of the exactification** (Koshikawa, Construction 2.17): a morphism
of `δ_log`-rings `f : (A, M) → (B, L)`, with `L` cancellative, whose monoid map composed with an
exact `k : L →* N` is `h`, factors through the exactified `δ_log`-ring
`(A ⊗_{ℤ[M]} ℤ[M'], M')` of `h`. Its monoid map is the extension of the monoid map of `f` to
`M' = (h^gp)⁻¹(N)` (`MonoidHom.exactificationLift`). -/
noncomputable def exactificationLift (f : Hom D E) (hkf : k.comp f.monoidHom = h) :
    letI := D.extensionDeltaRing hp h.of_mem_exactification
    Hom (D.extension hp h.of_mem_exactification) E :=
  extensionLift f (MonoidHom.exactificationLift hk hkf) fun m => by
    rw [MonoidHom.codRestrict_apply]
    exact MonoidHom.exactificationLift_of hk hkf m

variable (f : Hom D E) (hkf : k.comp f.monoidHom = h)

@[simp]
theorem exactificationLift_monoidHom :
    letI := D.extensionDeltaRing hp h.of_mem_exactification
    (exactificationLift hp hk f hkf).monoidHom = MonoidHom.exactificationLift hk hkf :=
  extensionLift_monoidHom _ _ _

@[simp]
theorem exactificationLift_ringHom_algebraMap (a : A) :
    letI := D.extensionDeltaRing hp h.of_mem_exactification
    (exactificationLift hp hk f hkf).ringHom (algebraMap A _ a) = f.ringHom a :=
  extensionLift_ringHom_algebraMap _ _ _ a

@[simp]
theorem exactificationLift_ringHom_of (x : h.exactification) :
    letI := D.extensionDeltaRing hp h.of_mem_exactification
    (exactificationLift hp hk f hkf).ringHom (PrelogPushout.of α _ x) =
      γ (MonoidHom.exactificationLift hk hkf x) :=
  extensionLift_ringHom_of _ _ _ x

/-- The factorization through the exactification restricts to `f` along
`(A, M) → (A ⊗_{ℤ[M]} ℤ[M'], M')`. -/
@[simp]
theorem exactificationLift_comp_toExtension :
    letI := D.extensionDeltaRing hp h.of_mem_exactification
    (exactificationLift hp hk f hkf).comp (D.toExtension hp h.of_mem_exactification) = f :=
  extensionLift_comp_toExtension _ _ _

/-- Uniqueness of the factorization through the exactification: a morphism of `δ_log`-rings out of
the exactified `δ_log`-ring restricting to `f` is `exactificationLift hp hk f hkf`. -/
theorem eq_exactificationLift :
    letI := D.extensionDeltaRing hp h.of_mem_exactification
    ∀ F : Hom (D.extension hp h.of_mem_exactification) E,
      F.comp (D.toExtension hp h.of_mem_exactification) = f →
        F = exactificationLift hp hk f hkf := by
  let := D.extensionDeltaRing hp h.of_mem_exactification
  intro F hF
  refine eq_extensionLift f _ _ F hF (MonoidHom.eq_exactificationLift hk hkf _ ?_)
  rw [← hF, Hom.comp_monoidHom, toExtension_monoidHom]

variable [IsCancelMul N]

/-- The monoid map of the factorization through the exactification, composed with `k`, is the
exact homomorphism `h' : M' →* N`. -/
theorem comp_exactificationLift_monoidHom :
    letI := D.extensionDeltaRing hp h.of_mem_exactification
    k.comp (exactificationLift hp hk f hkf).monoidHom = h.exactificationHom := by
  rw [exactificationLift_monoidHom, MonoidHom.comp_exactificationLift]

/-- The factorization through the exactification is a map over `(R, N)`: if `(ψ, k)` is a map of
prelog rings `(B, L) → (R, N)` with `ψ ∘ f = π`, then `ψ` composed with the ring map of the
factorization is the map `A' → R` of the exactification. -/
theorem comp_exactificationLift_ringHom {R : Type*} [CommSemiring R] {π : A →+* R} {β : N →* R}
    (hβ : ∀ m, β (h m) = π (α m)) {ψ : B →+* R} (hψ : ψ.comp f.ringHom = π)
    (hkγ : ∀ l, β (k l) = ψ (γ l)) :
    letI := D.extensionDeltaRing hp h.of_mem_exactification
    ψ.comp (exactificationLift hp hk f hkf).ringHom =
      PrelogPushout.exactificationMap h π hβ := by
  let := D.extensionDeltaRing hp h.of_mem_exactification
  refine PrelogPushout.ringHom_ext (fun a => ?_) (fun x => ?_)
  · rw [RingHom.comp_apply, exactificationLift_ringHom_algebraMap, ← RingHom.comp_apply, hψ,
      PrelogPushout.exactificationMap_algebraMap]
  · rw [RingHom.comp_apply, exactificationLift_ringHom_of, ← hkγ,
      PrelogPushout.exactificationMap_of, ← MonoidHom.comp_apply k,
      MonoidHom.comp_exactificationLift]

/-- The factorization through the exactification carries the ideal `I'`, the kernel of
`A' → R`, into the kernel of `ψ : B → R`. -/
theorem map_ker_exactificationMap_le {R : Type*} [CommSemiring R] {π : A →+* R} {β : N →* R}
    (hβ : ∀ m, β (h m) = π (α m)) {ψ : B →+* R} (hψ : ψ.comp f.ringHom = π)
    (hkγ : ∀ l, β (k l) = ψ (γ l)) :
    letI := D.extensionDeltaRing hp h.of_mem_exactification
    (RingHom.ker (PrelogPushout.exactificationMap h π hβ)).map
      (exactificationLift hp hk f hkf).ringHom ≤ RingHom.ker ψ := by
  let := D.extensionDeltaRing hp h.of_mem_exactification
  rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker,
    comp_exactificationLift_ringHom hk f hkf hβ hψ hkγ]

end DeltaLogStructure

end TauCeti
