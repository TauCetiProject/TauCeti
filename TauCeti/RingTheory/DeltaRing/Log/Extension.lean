/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.PrelogPushout
public import TauCeti.RingTheory.DeltaRing.Log.Groupification
public import TauCeti.RingTheory.WittVector.Truncated.Teichmuller

import Mathlib.Tactic.FinCases

/-!
# Extending a `δ_log`-ring along `M ⊆ N ⊆ M^gp`

Let `(A, α : M →* A, δ_log)` be a `δ_log`-ring with `p` in the Jacobson radical of `A`, and let
`N` be a submonoid of the group completion `M^gp` containing the image of `M`. Then the ring
`A' = A ⊗_{ℤ[M]} ℤ[N]` (`TauCeti.PrelogPushout`), with its prelog structure `N → A'`, carries a
unique `δ`-structure for which `A → A'` is a `δ`-map and `(A', N)`, with the extension of
`δ_log` to `M^gp` (`TauCeti.DeltaLogStructure.deltaLogGp`), is a `δ_log`-ring. Every morphism of
`δ_log`-rings out of `(A, M)` whose monoid map extends to `N` factors uniquely through
`(A, M) → (A', N)` (Koshikawa, Proposition 2.16). This is the construction behind the
exactification of `δ_log`-triples, where `N = (h^gp)⁻¹(N')` for a surjection `h : M → N'`.

The `δ`-structure is constructed as a section of the zeroth coordinate of the length-two Witt
vectors `W₂(A')` (`TauCeti.DeltaRing.equivWittSection`), with no `p`-torsion-freeness hypothesis:
the section is `A' → W₂(A')`, induced by the Witt section `x ↦ (x, δ x)` of `A` and by
`n ↦ [n] * (1, δ_log n)` on `N`, where `[n]` is the Teichmüller representative. These agree on
`M` because `(α m, δ (α m)) = [α m] * (1, δ_log m)`. No integrality of `M` is needed.

## Main definitions

* `TauCeti.DeltaLogStructure.extensionDeltaRing`: the `δ`-structure on `A ⊗_{ℤ[M]} ℤ[N]`.
* `TauCeti.DeltaLogStructure.extension`: the `δ_log`-structure on `N → A ⊗_{ℤ[M]} ℤ[N]`.
* `TauCeti.DeltaLogStructure.toExtension`: the morphism `(A, M) → (A ⊗_{ℤ[M]} ℤ[N], N)`.
* `TauCeti.DeltaLogStructure.extensionLift`: the factorization of a morphism of `δ_log`-rings
  out of `(A, M)` whose monoid map extends to `N`.

## Main statements

* `TauCeti.DeltaLogStructure.isDeltaMap_algebraMap_extensionDeltaRing`: `A → A'` is a `δ`-map.
* `TauCeti.DeltaLogStructure.eq_extensionDeltaRing`: uniqueness of the `δ`-structure.
* `TauCeti.DeltaLogStructure.extensionLift_comp_toExtension` and
  `TauCeti.DeltaLogStructure.eq_extensionLift`: the universal property of `(A', N)`.

## References

* T. Koshikawa, *Logarithmic prismatic cohomology I*, §2, Proposition 2.16.
-/

public section

namespace TauCeti

namespace DeltaLogStructure

open DeltaRing TruncatedWittVector Algebra

variable {p : ℕ} [Fact p.Prime] {A M : Type*} [CommRing A] [DeltaRing p A] [CommMonoid M]
  {α : M →* A} (D : DeltaLogStructure p α) (hp : (p : A) ∈ Ring.jacobson A)
  {N : Submonoid (GrothendieckGroup M)} (hN : ∀ m, GrothendieckGroup.of m ∈ N)

section WittSection

/-- The monoid homomorphism `N →* W₂(A')`, `n ↦ [n] * (1, δ_log n)`, where `A'` is the pushout
`A ⊗_{ℤ[M]} ℤ[N]`. -/
private noncomputable def extensionWittLog :
    N →* TruncatedWittVector p 2 (PrelogPushout α (GrothendieckGroup.of.codRestrict N hN)) :=
  (teichmuller p 2).comp (PrelogPushout.of α _) *
    ((TruncatedWittVector.map (p := p) 2 (algebraMap A _)).toMonoidHom.comp
      ((Units.coeHom _).comp ((D.wittLogGp hp).comp N.subtype)))

private theorem extensionWittLog_apply (n : N) :
    extensionWittLog D hp hN n =
      teichmuller p 2 (PrelogPushout.of α _ n) *
        TruncatedWittVector.map 2 (algebraMap A _) (D.wittLogGp hp n) :=
  (rfl)

/-- The Witt section of the extended `δ`-structure, `A' → W₂(A')`. -/
private noncomputable def extensionWittSection :
    PrelogPushout α (GrothendieckGroup.of.codRestrict N hN) →+*
      TruncatedWittVector p 2 (PrelogPushout α (GrothendieckGroup.of.codRestrict N hN)) :=
  PrelogPushout.lift ((TruncatedWittVector.map 2 (algebraMap A _)).comp (wittSection p A))
    (extensionWittLog D hp hN) fun m => by
      rw [extensionWittLog_apply, PrelogPushout.of_apply, ← map_teichmuller, RingHom.comp_apply,
        D.wittSection_eq_teichmuller_mul_wittLog, map_mul, wittVector_truncate_teichmuller,
        MonoidHom.codRestrict_apply, coe_wittLogGp_of]

private theorem extensionWittSection_algebraMap (a : A) :
    extensionWittSection D hp hN (algebraMap A _ a) =
      TruncatedWittVector.map 2 (algebraMap A _) (wittSection p A a) :=
  PrelogPushout.lift_algebraMap _ _ _ a

private theorem extensionWittSection_of (n : N) :
    extensionWittSection D hp hN (PrelogPushout.of α _ n) = extensionWittLog D hp hN n :=
  PrelogPushout.lift_of _ _ _ n

private theorem constantCoeff_comp_extensionWittSection :
    constantCoeff.comp (extensionWittSection D hp hN) = RingHom.id _ := by
  refine PrelogPushout.ringHom_ext (fun a => ?_) (fun n => ?_)
  · simp [extensionWittSection_algebraMap, constantCoeff_apply]
  · simp [extensionWittSection_of, extensionWittLog_apply, constantCoeff_apply]

end WittSection

/-- The `δ`-structure on `A ⊗_{ℤ[M]} ℤ[N]`, for a `δ_log`-ring `(A, M)` with `p` in the Jacobson
radical of `A` and a submonoid `N` of `M^gp` containing the image of `M` (Koshikawa,
Proposition 2.16). It is the only `δ`-structure for which `A → A ⊗_{ℤ[M]} ℤ[N]` is a `δ`-map and
`δ (1 ⊗ n) = (1 ⊗ n) ^ p * δ_log n` for the extension `deltaLogGp` of `δ_log`
(`eq_extensionDeltaRing`). -/
@[instance_reducible]
noncomputable def extensionDeltaRing :
    DeltaRing p (PrelogPushout α (GrothendieckGroup.of.codRestrict N hN)) :=
  let d := (equivWittSection p _).symm
    ⟨extensionWittSection D hp hN, constantCoeff_comp_extensionWittSection D hp hN⟩
  have hd (x) : d.delta x = (extensionWittSection D hp hN x).coeff 1 :=
    delta_equivWittSection_symm p _ _ x
  { delta x := (extensionWittSection D hp hN x).coeff 1
    delta_zero := by simpa only [hd] using d.delta_zero
    delta_one := by simpa only [hd] using d.delta_one
    delta_add x y := by simpa only [hd] using d.delta_add x y
    delta_mul x y := by simpa only [hd] using d.delta_mul x y }

private theorem delta_extensionDeltaRing
    (x : PrelogPushout α (GrothendieckGroup.of.codRestrict N hN)) :
    (D.extensionDeltaRing hp hN).delta x = (extensionWittSection D hp hN x).coeff 1 :=
  rfl

private theorem wittSection_extensionDeltaRing :
    @wittSection p _ _ _ (D.extensionDeltaRing hp hN) = extensionWittSection D hp hN := by
  let := D.extensionDeltaRing hp hN
  ext x i
  fin_cases i
  · simpa [constantCoeff_apply] using
      congr($(constantCoeff_comp_extensionWittSection D hp hN) x).symm
  · exact (wittSection_coeff_one p _ x).trans (delta_extensionDeltaRing D hp hN x)

/-- The structure map `A → A ⊗_{ℤ[M]} ℤ[N]` is a `δ`-map for the extended `δ`-structure. -/
theorem isDeltaMap_algebraMap_extensionDeltaRing :
    letI := D.extensionDeltaRing hp hN
    IsDeltaMap p (algebraMap A (PrelogPushout α (GrothendieckGroup.of.codRestrict N hN))) := by
  let := D.extensionDeltaRing hp hN
  rw [isDeltaMap_iff_wittSection_comp, wittSection_extensionDeltaRing]
  exact RingHom.ext (extensionWittSection_algebraMap D hp hN)

/-- The extended `δ`-structure extends the `δ`-structure of `A`. -/
@[simp]
theorem delta_extensionDeltaRing_algebraMap (a : A) :
    (D.extensionDeltaRing hp hN).delta (algebraMap A _ a) = algebraMap A _ (delta p a) := by
  let := D.extensionDeltaRing hp hN
  exact ((D.isDeltaMap_algebraMap_extensionDeltaRing hp hN).map_delta a).symm

/-- The value of the extended `δ`-structure on the prelog structure:
`δ (1 ⊗ n) = (1 ⊗ n) ^ p * δ_log n`. -/
@[simp]
theorem delta_extensionDeltaRing_of (n : N) :
    (D.extensionDeltaRing hp hN).delta (PrelogPushout.of α _ n) =
      PrelogPushout.of α _ n ^ p * algebraMap A _ (D.deltaLogGp hp n) := by
  rw [delta_extensionDeltaRing, extensionWittSection_of, extensionWittLog_apply,
    teichmuller_mul_coeff, map_coeff, coeff_one_wittLogGp]
  simp

/-- Uniqueness of the extended `δ`-structure: a `δ`-structure on `A ⊗_{ℤ[M]} ℤ[N]` for which
`A → A ⊗_{ℤ[M]} ℤ[N]` is a `δ`-map and `δ (1 ⊗ n) = (1 ⊗ n) ^ p * δ_log n` for every `n ∈ N` is
`extensionDeltaRing` (Koshikawa, Proposition 2.16). -/
theorem eq_extensionDeltaRing
    (d : DeltaRing p (PrelogPushout α (GrothendieckGroup.of.codRestrict N hN)))
    (hd : IsDeltaMap p (algebraMap A (PrelogPushout α (GrothendieckGroup.of.codRestrict N hN))))
    (hdN : ∀ n : N, PrelogPushout.of α _ n ^ p * algebraMap A _ (D.deltaLogGp hp n) =
      d.delta (PrelogPushout.of α _ n)) :
    d = D.extensionDeltaRing hp hN := by
  apply (equivWittSection p _).injective
  refine Subtype.ext ?_
  rw [equivWittSection_apply, equivWittSection_apply, wittSection_extensionDeltaRing]
  refine PrelogPushout.ringHom_ext (fun a => ?_) (fun n => ?_)
  · rw [extensionWittSection_algebraMap]
    exact congr($((isDeltaMap_iff_wittSection_comp _).mp hd) a)
  · rw [extensionWittSection_of, extensionWittLog_apply]
    ext i
    fin_cases i
    · simp
    · simp [hdN]

/-- There is exactly one `δ`-structure on `A ⊗_{ℤ[M]} ℤ[N]` for which `A → A ⊗_{ℤ[M]} ℤ[N]` is a
`δ`-map and `δ (1 ⊗ n) = (1 ⊗ n) ^ p * δ_log n` for every `n ∈ N`, with `δ_log` extended to
`M^gp` (Koshikawa, Proposition 2.16). -/
theorem existsUnique_deltaRing_extension :
    ∃! d : DeltaRing p (PrelogPushout α (GrothendieckGroup.of.codRestrict N hN)),
      IsDeltaMap p (algebraMap A (PrelogPushout α (GrothendieckGroup.of.codRestrict N hN))) ∧
        ∀ n : N, PrelogPushout.of α _ n ^ p * algebraMap A _ (D.deltaLogGp hp n) =
          d.delta (PrelogPushout.of α _ n) :=
  ⟨D.extensionDeltaRing hp hN,
    ⟨D.isDeltaMap_algebraMap_extensionDeltaRing hp hN,
      fun n => (D.delta_extensionDeltaRing_of hp hN n).symm⟩,
    fun d hd => D.eq_extensionDeltaRing hp hN d hd.1 hd.2⟩

/-- The `δ_log`-structure on the prelog structure `N → A ⊗_{ℤ[M]} ℤ[N]`, for the extended
`δ`-structure, with `δ_log (1 ⊗ n)` the image of the extension `deltaLogGp` of `δ_log` to `M^gp`
(Koshikawa, Proposition 2.16). -/
noncomputable def extension :
    letI := D.extensionDeltaRing hp hN
    DeltaLogStructure p (PrelogPushout.of α (GrothendieckGroup.of.codRestrict N hN)) :=
  letI := D.extensionDeltaRing hp hN
  { deltaLog n := algebraMap A _ (D.deltaLogGp hp n)
    deltaLog_one := by simp
    pow_mul_deltaLog n := (D.delta_extensionDeltaRing_of hp hN n).symm
    deltaLog_mul m n := by simp [D.deltaLogGp_mul] }

/-- `δ_log (1 ⊗ n)` is the image of the extension of `δ_log` to `M^gp`. -/
@[simp]
theorem deltaLog_extension (n : N) :
    letI := D.extensionDeltaRing hp hN
    (D.extension hp hN).deltaLog n = algebraMap A _ (D.deltaLogGp hp n) :=
  (rfl)

/-- The morphism of `δ_log`-rings `(A, M) → (A ⊗_{ℤ[M]} ℤ[N], N)`. -/
noncomputable def toExtension :
    letI := D.extensionDeltaRing hp hN
    Hom D (D.extension hp hN) :=
  letI := D.extensionDeltaRing hp hN
  { ringHom := algebraMap A _
    monoidHom := GrothendieckGroup.of.codRestrict N hN
    map_delta a := (D.delta_extensionDeltaRing_algebraMap hp hN a).symm
    apply_monoidHom m := PrelogPushout.of_apply _ _ m
    deltaLog_monoidHom m := by
      rw [deltaLog_extension, MonoidHom.codRestrict_apply, deltaLogGp_of] }

@[simp]
theorem toExtension_ringHom :
    letI := D.extensionDeltaRing hp hN
    (D.toExtension hp hN).ringHom =
      algebraMap A (PrelogPushout α (GrothendieckGroup.of.codRestrict N hN)) :=
  (rfl)

@[simp]
theorem toExtension_monoidHom :
    letI := D.extensionDeltaRing hp hN
    (D.toExtension hp hN).monoidHom = GrothendieckGroup.of.codRestrict N hN :=
  (rfl)

section Lift

variable {B L : Type*} [CommRing B] [DeltaRing p B] [CommMonoid L] {β : L →* B}
  {E : DeltaLogStructure p β}

/-- For a morphism of `δ_log`-rings `f : (A, M) → (B, L)` and an extension `g : N →* L` of its
monoid map, `δ_log (g n) = f (δ_log n)` for the extension of `δ_log` to `M^gp`. -/
theorem deltaLog_apply_eq_deltaLogGp (f : Hom D E) {g : N →* L}
    (hg : ∀ m, g (GrothendieckGroup.of.codRestrict N hN m) = f.monoidHom m) (n : N) :
    E.deltaLog (g n) = f.ringHom (D.deltaLogGp hp n) := by
  obtain ⟨a, b, h⟩ : ∃ a b : M,
      (n : GrothendieckGroup M) * GrothendieckGroup.of b = GrothendieckGroup.of a :=
    ⟨_, _, (Localization.monoidOf ⊤).sec_spec (n : GrothendieckGroup M)⟩
  have hN' : n * GrothendieckGroup.of.codRestrict N hN b =
      GrothendieckGroup.of.codRestrict N hN a :=
    Subtype.ext h
  have hE := congrArg (fun n => E.deltaLog (g n)) hN'
  simp only [map_mul, hg, E.deltaLog_mul, f.deltaLog_monoidHom] at hE
  have hD := congrArg f.ringHom (D.deltaLogGp_mul_correction hp h)
  rw [map_mul] at hD
  refine ((D.isUnit_correction hp b).map f.ringHom).mul_right_cancel ?_
  rw [hD, map_sub, ← hE, ← f.correction_monoidHom, correction_apply, f.deltaLog_monoidHom]
  ring

variable {D hp hN}

/-- The factorization of a morphism of `δ_log`-rings `f : (A, M) → (B, L)` through
`(A ⊗_{ℤ[M]} ℤ[N], N)`, for an extension `g : N →* L` of its monoid map (Koshikawa,
Proposition 2.16). Its ring map is induced by `f` and `β ∘ g`, and its monoid map is `g`. -/
noncomputable def extensionLift (f : Hom D E) (g : N →* L)
    (hg : ∀ m, g (GrothendieckGroup.of.codRestrict N hN m) = f.monoidHom m) :
    letI := D.extensionDeltaRing hp hN
    Hom (D.extension hp hN) E :=
  letI := D.extensionDeltaRing hp hN
  { ringHom := PrelogPushout.lift f.ringHom (β.comp g) fun m => by
      rw [MonoidHom.comp_apply, hg, f.apply_monoidHom]
    monoidHom := g
    map_delta := by
      refine ((isDeltaMap_iff_wittSection_comp _).mpr ?_).map_delta
      rw [wittSection_extensionDeltaRing]
      refine PrelogPushout.ringHom_ext (fun a => ?_) (fun n => ?_)
      · rw [RingHom.comp_apply, RingHom.comp_apply, PrelogPushout.lift_algebraMap,
          extensionWittSection_algebraMap, ← RingHom.comp_apply (TruncatedWittVector.map 2 _),
          ← TruncatedWittVector.map_comp, PrelogPushout.lift_comp_algebraMap]
        exact congr($((isDeltaMap_iff_wittSection_comp f.ringHom).mp ⟨f.map_delta⟩) a)
      · rw [RingHom.comp_apply, RingHom.comp_apply, PrelogPushout.lift_of, extensionWittSection_of,
          extensionWittLog_apply, map_mul, map_teichmuller, PrelogPushout.lift_of,
          MonoidHom.comp_apply, E.wittSection_eq_teichmuller_mul_wittLog,
          wittVector_truncate_teichmuller, ← RingHom.comp_apply (TruncatedWittVector.map 2 _),
          ← TruncatedWittVector.map_comp,
          PrelogPushout.lift_comp_algebraMap]
        congr 1
        ext i
        fin_cases i
        · simp
        · simp [D.deltaLog_apply_eq_deltaLogGp hp hN f hg]
    apply_monoidHom n := by rw [PrelogPushout.lift_of, MonoidHom.comp_apply]
    deltaLog_monoidHom n := by
      rw [D.deltaLog_apply_eq_deltaLogGp hp hN f hg, deltaLog_extension,
        PrelogPushout.lift_algebraMap] }

/-- The monoid map of `extensionLift f g hg` is `g`. -/
@[simp]
theorem extensionLift_monoidHom (f : Hom D E) (g : N →* L)
    (hg : ∀ m, g (GrothendieckGroup.of.codRestrict N hN m) = f.monoidHom m) :
    letI := D.extensionDeltaRing hp hN
    (extensionLift f g hg).monoidHom = g :=
  (rfl)

/-- The ring map of `extensionLift f g hg` restricts to the ring map of `f` on `A`. -/
@[simp]
theorem extensionLift_ringHom_algebraMap (f : Hom D E) (g : N →* L)
    (hg : ∀ m, g (GrothendieckGroup.of.codRestrict N hN m) = f.monoidHom m) (a : A) :
    letI := D.extensionDeltaRing hp hN
    (extensionLift f g hg).ringHom (algebraMap A _ a) = f.ringHom a :=
  PrelogPushout.lift_algebraMap _ _ _ a

/-- The ring map of `extensionLift f g hg` sends `1 ⊗ n` to `β (g n)`. -/
@[simp]
theorem extensionLift_ringHom_of (f : Hom D E) (g : N →* L)
    (hg : ∀ m, g (GrothendieckGroup.of.codRestrict N hN m) = f.monoidHom m) (n : N) :
    letI := D.extensionDeltaRing hp hN
    (extensionLift f g hg).ringHom (PrelogPushout.of α _ n) = β (g n) :=
  PrelogPushout.lift_of _ _ _ n

/-- The factorization `extensionLift f g hg` restricts to `f` along `(A, M) → (A', N)`. -/
@[simp]
theorem extensionLift_comp_toExtension (f : Hom D E) (g : N →* L)
    (hg : ∀ m, g (GrothendieckGroup.of.codRestrict N hN m) = f.monoidHom m) :
    letI := D.extensionDeltaRing hp hN
    (extensionLift f g hg).comp (D.toExtension hp hN) = f := by
  let := D.extensionDeltaRing hp hN
  ext x
  · rw [Hom.comp_ringHom, RingHom.comp_apply, toExtension_ringHom,
      extensionLift_ringHom_algebraMap]
  · rw [Hom.comp_monoidHom, MonoidHom.comp_apply, toExtension_monoidHom, extensionLift_monoidHom,
      hg]

/-- Two morphisms of `δ_log`-rings out of `(A ⊗_{ℤ[M]} ℤ[N], N)` are equal when their monoid maps
are equal and their composites with `(A, M) → (A ⊗_{ℤ[M]} ℤ[N], N)` are equal. -/
theorem hom_ext_extension :
    letI := D.extensionDeltaRing hp hN
    ∀ {F G : Hom (D.extension hp hN) E}, F.comp (D.toExtension hp hN) =
      G.comp (D.toExtension hp hN) → F.monoidHom = G.monoidHom → F = G := by
  let := D.extensionDeltaRing hp hN
  intro F G h₁ h₂
  refine Hom.ext (PrelogPushout.ringHom_ext (fun a => ?_) (fun n => ?_)) h₂
  · have h := congr($(congrArg Hom.ringHom h₁) a)
    rwa [Hom.comp_ringHom, Hom.comp_ringHom, RingHom.comp_apply, RingHom.comp_apply,
      toExtension_ringHom] at h
  · rw [← F.apply_monoidHom, ← G.apply_monoidHom, h₂]

/-- Uniqueness of the factorization through `(A ⊗_{ℤ[M]} ℤ[N], N)` (Koshikawa,
Proposition 2.16). -/
theorem eq_extensionLift (f : Hom D E) (g : N →* L)
    (hg : ∀ m, g (GrothendieckGroup.of.codRestrict N hN m) = f.monoidHom m) :
    letI := D.extensionDeltaRing hp hN
    ∀ F : Hom (D.extension hp hN) E, F.comp (D.toExtension hp hN) = f → F.monoidHom = g →
      F = extensionLift f g hg := by
  let := D.extensionDeltaRing hp hN
  intro F hF hFg
  exact hom_ext_extension (by rw [hF, extensionLift_comp_toExtension]) hFg

end Lift

end DeltaLogStructure

end TauCeti
