/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.AdicCompletion.Limit
public import TauCeti.Algebra.Group.Action.Pow
public import TauCeti.RingTheory.Ideal.Operations

/-!
# Cofinal quotient systems of an adic completion

The completion of a ring for an ideal `I` can be computed using a decreasing sequence `K n`
with `K n ≤ I ^ n`, provided each `K n` contains a power of `I`. This applies, for example,
to the sums of the separately extended powers of two ideals in a tensor product.

Using `AdicCompletion.toQuotient`, the projections onto these quotients form a limit cone,
and when a power of
`I` lies in `J` they assemble into an `R`-algebra homomorphism `AdicCompletion I R →ₐ[R]
AdicCompletion J R` (`AdicCompletion.ofPowLe`), giving an isomorphism `AdicCompletion.equivOfPowLe`
whenever `I` and `J` have mutually cofinal powers (for instance when they share a finitely
generated radical). Similarly, for any `R`-module `M`, mutually cofinal module filtrations
`I ^ m • ⊤ ≤ J ^ n • ⊤` yield canonical `R`-linear maps (`AdicCompletion.linearMapOfPowSMulTopLe`)
and equivalences (`AdicCompletion.linearEquivOfPowSMulTopLe`) between `AdicCompletion I M` and
`AdicCompletion J M`, specializing both to mutually cofinal ideal powers
(`AdicCompletion.linearMapOfPowLe`, `AdicCompletion.linearEquivOfPowLe`) and to ideals with
`I • ⊤ = J • ⊤` on `M` (`AdicCompletion.linearEquivOfSMulTopEq`). The
limit-cone and completion-comparison results require neither finite generation nor completeness of
the original ring.

Reference: Grothendieck–Dieudonné, EGA I, Ch. 0, §7.2 and 7.7.1.
-/

public section

open CategoryTheory Limits Opposite

namespace AdicCompletion

variable {R : Type u} [CommRing R] (I : Ideal R)

variable (K : ℕ → Ideal R) (hK : Antitone K)

variable (hopen : ∀ n, ∃ k : ℕ, I ^ k ≤ K n)

/-- The cone from the adic completion to a decreasing system of open ideal quotients. -/
noncomputable abbrev quotientCone : Cone (TauCeti.antitoneQuotientDiagram K hK) where
  pt := CommRingCat.of (AdicCompletion I R)
  π.app n := CommRingCat.ofHom (toQuotient I (hopen n.unop))
  π.naturality _ _ f := by
    ext x
    exact (factor_toQuotient I _ _ (hK (leOfHom f.unop)) x).symm

variable (hle : ∀ n, K n ≤ I ^ n)

/-- A compatible family of maps to ideal quotients finer than the power quotients induces
a map to the adic completion. The source may lie in any universe. -/
noncomputable def liftQuotientRingHom {D : Type*} [NonAssocSemiring D]
    (f : ∀ n, D →+* R ⧸ K n)
    (hf : ∀ {m n} (h : m ≤ n), (Ideal.Quotient.factor (hK h)).comp (f n) = f m) :
    D →+* AdicCompletion I R :=
  liftRingHom I (fun n ↦ (Ideal.Quotient.factor (hle n)).comp (f n)) (by
    intro m n h
    ext x
    have hx := congrArg (fun g : D →+* R ⧸ K m ↦ Ideal.Quotient.factor (hle m) (g x))
      (hf h)
    simpa only [Ideal.Quotient.factorPow, RingHom.comp_apply,
      Ideal.Quotient.factor_comp_apply] using hx)

/-- The induced map recovers each member of the compatible family under projection. -/
@[simp]
theorem toQuotient_comp_liftQuotientRingHom {D : Type*} [NonAssocSemiring D]
    (f : ∀ n, D →+* R ⧸ K n)
    (hf : ∀ {m n} (h : m ≤ n), (Ideal.Quotient.factor (hK h)).comp (f n) = f m)
    (n : ℕ) :
    (toQuotient I (hopen n)).comp (liftQuotientRingHom I K hK hle f hf) = f n := by
  ext x
  obtain ⟨k, hk⟩ := hopen n
  have hl : I ^ max k n ≤ K n := (Ideal.pow_le_pow_right (le_max_left k n)).trans hk
  rw [RingHom.comp_apply, toQuotient_eq I (hopen n) hl]
  dsimp only [liftQuotientRingHom]
  -- Abstract the compatibility proof so rewriting does not try to synthesize it again.
  generalize_proofs
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [evalₐ_liftRingHom I _ (by assumption)]
  simpa only [RingHom.comp_apply, Ideal.Quotient.factor_comp_apply] using
      RingHom.congr_fun (hf (le_max_right k n)) x

include hle in
/-- Maps to an adic completion are determined by their projections to a cofinal quotient
system. -/
theorem toQuotient_ext {D : Type*} [NonAssocSemiring D]
    {f g : D →+* AdicCompletion I R}
    (h : ∀ n, (toQuotient I (hopen n)).comp f = (toQuotient I (hopen n)).comp g) :
    f = g := by
  apply RingHom.ext
  intro x
  apply ext_evalₐ
  intro n
  have hx := congrArg (fun z ↦ Ideal.Quotient.factor (hle n) z) (RingHom.congr_fun (h n) x)
  simpa only [RingHom.comp_apply,
    factor_toQuotient I (hopen n) ⟨n, le_rfl⟩ (hle n), toQuotient_pow,
    AlgHom.coe_toRingHom] using hx

/-- A decreasing quotient system between cofinal powers of `I` has the `I`-adic completion
as its limit in commutative rings. -/
noncomputable def isLimitQuotientCone : IsLimit (quotientCone I K hK hopen) := by
  let hf (s : Cone (TauCeti.antitoneQuotientDiagram K hK)) {m n : ℕ} (h : m ≤ n) :=
    congrArg CommRingCat.Hom.hom (s.w (homOfLE h).op)
  refine
    { lift := fun s ↦ CommRingCat.ofHom
        (liftQuotientRingHom I K hK hle (fun n ↦ (s.π.app (op n)).hom) (hf s))
      fac := fun s n ↦ CommRingCat.hom_ext
        (toQuotient_comp_liftQuotientRingHom I K hK hopen hle _ (hf s) n.unop)
      uniq := ?_ }
  intro s m hm
  apply CommRingCat.hom_ext
  apply toQuotient_ext I K hopen hle
  intro n
  exact (congrArg CommRingCat.Hom.hom (hm (op n))).trans
    (toQuotient_comp_liftQuotientRingHom I K hK hopen hle _ (hf s) n).symm

section PowLe

variable {I}

private theorem ofPowLe_aux {J : Ideal R} (hIJ : ∃ k : ℕ, I ^ k ≤ J) {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow J hmn).comp (toQuotient I (Ideal.exists_pow_le_pow hIJ n)) =
      toQuotient I (Ideal.exists_pow_le_pow hIJ m) :=
  RingHom.ext fun x ↦ factor_toQuotient I _ _ (Ideal.pow_le_pow_right hmn) x

/-- When a power of `I` is contained in `J`, the projections onto `R ⧸ J ^ n` assemble into an
`R`-algebra homomorphism `AdicCompletion I R →ₐ[R] AdicCompletion J R`. The resulting map does not
depend on the chosen exponent. -/
noncomputable def ofPowLe {J : Ideal R} (hIJ : ∃ k : ℕ, I ^ k ≤ J) :
    AdicCompletion I R →ₐ[R] AdicCompletion J R :=
  let f := liftRingHom J (fun n ↦ toQuotient I (Ideal.exists_pow_le_pow hIJ n)) (ofPowLe_aux hIJ)
  { f with
    toFun := f
    commutes' := fun r ↦ ext_evalₐ fun n ↦ by
      simpa only [f, algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, toQuotient_of,
        evalₐ_of] using
        evalₐ_liftRingHom J (fun m ↦ toQuotient I (Ideal.exists_pow_le_pow hIJ m)) (ofPowLe_aux hIJ)
          n (of I R r) }

/-- Evaluating `ofPowLe hIJ` modulo `J ^ n` recovers `toQuotient`. -/
@[simp]
theorem evalₐ_ofPowLe {J : Ideal R} (hIJ : ∃ k : ℕ, I ^ k ≤ J) (n : ℕ)
    (x : AdicCompletion I R) :
    evalₐ J n (ofPowLe hIJ x) = toQuotient I (Ideal.exists_pow_le_pow hIJ n) x :=
  evalₐ_liftRingHom J (fun m ↦ toQuotient I (Ideal.exists_pow_le_pow hIJ m)) (ofPowLe_aux hIJ) n x

/-- Projecting `ofPowLe hIJ` onto any open ideal quotient for `J` recovers `toQuotient` for `I`. -/
@[simp]
theorem toQuotient_ofPowLe {J L : Ideal R} (hIJ : ∃ k : ℕ, I ^ k ≤ J)
    (hJL : ∃ n : ℕ, J ^ n ≤ L) (x : AdicCompletion I R) :
    toQuotient J hJL (ofPowLe hIJ x) = toQuotient I (Ideal.exists_pow_le_trans hIJ hJL) x := by
  rw [toQuotient_eq J hJL hJL.choose_spec, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    evalₐ_ofPowLe hIJ hJL.choose, factor_toQuotient I _ _ hJL.choose_spec]

/-- `ofPowLe` commutes with the canonical maps from `R` into the completions. -/
@[simp]
theorem ofPowLe_of {J : Ideal R} (hIJ : ∃ k : ℕ, I ^ k ≤ J) (r : R) :
    ofPowLe hIJ (of I R r) = of J R r :=
  ext_evalₐ fun n ↦ by
    rw [evalₐ_ofPowLe hIJ n, toQuotient_of, evalₐ_of]

/-- `ofPowLe` is independent of the proof that a power of `I` lies in `J`, and composes
functorially across chains of ideals. -/
theorem ofPowLe_comp {J L : Ideal R} (hJL : ∃ k : ℕ, J ^ k ≤ L) (hIJ : ∃ k : ℕ, I ^ k ≤ J) :
    (ofPowLe hJL).comp (ofPowLe hIJ) = ofPowLe (Ideal.exists_pow_le_trans hIJ hJL) :=
  AlgHom.ext fun x ↦ ext_evalₐ fun n ↦ by
    rw [AlgHom.comp_apply, evalₐ_ofPowLe hJL n, toQuotient_ofPowLe hIJ _, evalₐ_ofPowLe _ n]

/-- Pointwise form of `AdicCompletion.ofPowLe_comp`. -/
@[simp]
theorem ofPowLe_ofPowLe {J L : Ideal R} (hJL : ∃ k : ℕ, J ^ k ≤ L) (hIJ : ∃ k : ℕ, I ^ k ≤ J)
    (x : AdicCompletion I R) :
    ofPowLe hJL (ofPowLe hIJ x) = ofPowLe (Ideal.exists_pow_le_trans hIJ hJL) x :=
  DFunLike.congr_fun (ofPowLe_comp hJL hIJ) x

/-- On a single ideal, `ofPowLe` is the identity algebra homomorphism. -/
@[simp]
theorem ofPowLe_id (hII : ∃ k : ℕ, I ^ k ≤ I) :
    ofPowLe hII = AlgHom.id R (AdicCompletion I R) :=
  AlgHom.ext fun x ↦ ext_evalₐ fun n ↦ by
    rw [evalₐ_ofPowLe hII n, toQuotient_pow, RingHom.coe_coe, AlgHom.id_apply]

/-- When `I ≤ J`, `ofPowLe` agrees with the functorial map `mapₐ (AlgHom.id A R)` for any scalar
ring `A`. -/
theorem ofPowLe_eq_mapₐ_id {A : Type*} [CommRing A] [Algebra A R] {J : Ideal R}
    (hIJ : ∃ k : ℕ, I ^ k ≤ J) (hle : I ≤ J.comap (AlgHom.id A R)) :
    (ofPowLe hIJ).restrictScalars A = mapₐ (AlgHom.id A R) hle :=
  AlgHom.ext fun x ↦ ext_evalₐ fun n ↦ by
    have hpow : I ^ n ≤ J ^ n :=
      Ideal.pow_right_mono (fun _ hr ↦ Ideal.mem_comap.mp (hle hr)) n
    rw [AlgHom.restrictScalars_apply, evalₐ_ofPowLe hIJ n, toQuotient_eq I _ hpow, evalₐ_mapₐ]
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (evalₐ I n x)
    simp [← hr]

/-- Two ideals with mutually cofinal powers have canonically isomorphic adic completions. -/
noncomputable def equivOfPowLe {J : Ideal R} (hIJ : ∃ k : ℕ, I ^ k ≤ J)
    (hJI : ∃ k : ℕ, J ^ k ≤ I) :
    AdicCompletion I R ≃ₐ[R] AdicCompletion J R :=
  AlgEquiv.ofAlgHom (ofPowLe hIJ) (ofPowLe hJI)
    ((ofPowLe_comp hIJ hJI).trans (ofPowLe_id _))
    ((ofPowLe_comp hJI hIJ).trans (ofPowLe_id _))

/-- As an algebra homomorphism, `equivOfPowLe` is `ofPowLe`. -/
@[simp]
theorem toAlgHom_equivOfPowLe {J : Ideal R} (hIJ : ∃ k : ℕ, I ^ k ≤ J) (hJI : ∃ k : ℕ, J ^ k ≤ I) :
    (equivOfPowLe hIJ hJI : AdicCompletion I R →ₐ[R] AdicCompletion J R) = ofPowLe hIJ := by
  rw [equivOfPowLe]; exact AlgEquiv.toAlgHom_ofAlgHom _ _ _ _

/-- Applying `equivOfPowLe` agrees with `ofPowLe`. -/
@[simp]
theorem equivOfPowLe_apply {J : Ideal R} (hIJ : ∃ k : ℕ, I ^ k ≤ J)
    (hJI : ∃ k : ℕ, J ^ k ≤ I) (x : AdicCompletion I R) :
    equivOfPowLe hIJ hJI x = ofPowLe hIJ x := by
  rw [equivOfPowLe, AlgEquiv.ofAlgHom_apply]

/-- On a single ideal, `equivOfPowLe` is the identity algebra isomorphism. -/
@[simp]
theorem equivOfPowLe_refl (h₁ h₂ : ∃ k : ℕ, I ^ k ≤ I) :
    equivOfPowLe h₁ h₂ = AlgEquiv.refl :=
  AlgEquiv.coe_toAlgHom_injective ((toAlgHom_equivOfPowLe h₁ h₂).trans (ofPowLe_id h₁))

/-- Swapping the ideal inclusions gives the inverse of `equivOfPowLe`. -/
@[simp]
theorem equivOfPowLe_symm {J : Ideal R} (hIJ : ∃ k : ℕ, I ^ k ≤ J) (hJI : ∃ k : ℕ, J ^ k ≤ I) :
    (equivOfPowLe hIJ hJI).symm = equivOfPowLe hJI hIJ := by
  ext x; simp [equivOfPowLe]

/-- Composing `equivOfPowLe` across a chain of three ideals gives `equivOfPowLe` for the composite
cofinality bounds. -/
@[simp]
theorem equivOfPowLe_trans {J L : Ideal R} (hIJ : ∃ k : ℕ, I ^ k ≤ J)
    (hJI : ∃ k : ℕ, J ^ k ≤ I) (hJL : ∃ k : ℕ, J ^ k ≤ L) (hLJ : ∃ k : ℕ, L ^ k ≤ J) :
    (equivOfPowLe hIJ hJI).trans (equivOfPowLe hJL hLJ) =
      equivOfPowLe (Ideal.exists_pow_le_trans hIJ hJL) (Ideal.exists_pow_le_trans hLJ hJI) := by
  ext x; simp

/-- `equivOfPowLe` commutes with the canonical maps from `R` into the completions. -/
theorem equivOfPowLe_of {J : Ideal R} (hIJ : ∃ k : ℕ, I ^ k ≤ J)
    (hJI : ∃ k : ℕ, J ^ k ≤ I) (r : R) :
    equivOfPowLe hIJ hJI (of I R r) = of J R r := by
  rw [equivOfPowLe_apply, ofPowLe_of]

/-- If `I ≤ J` and some power of `J` lies in `I`, the functorial map
`mapₐ (AlgHom.id A R) : AdicCompletion I R →ₐ[A] AdicCompletion J R` is bijective for any scalar
ring `A`. -/
theorem mapₐ_id_bijective_of_pow_le {A : Type*} [CommRing A] [Algebra A R] {J : Ideal R}
    (hle : I ≤ J.comap (AlgHom.id A R)) (hJI : ∃ k : ℕ, J ^ k ≤ I) :
    Function.Bijective (mapₐ (AlgHom.id A R) hle) := by
  have hIJ : ∃ k : ℕ, I ^ k ≤ J :=
    ⟨1, (pow_one I).le.trans fun _ hr ↦ Ideal.mem_comap.mp (hle hr)⟩
  have hcoe : ⇑(mapₐ (AlgHom.id A R) hle) = ⇑(equivOfPowLe hIJ hJI) := funext fun x ↦ by
    rw [← ofPowLe_eq_mapₐ_id hIJ hle, AlgHom.restrictScalars_apply, equivOfPowLe_apply]
  exact hcoe ▸ (equivOfPowLe hIJ hJI).bijective

end PowLe

section ModulePowLe

open Pointwise

variable {M : Type*} [AddCommGroup M] [Module R M] {I J L : Ideal R}

/-- If every `J ^ n • ⊤` contains some `I ^ m • ⊤`, the level-`n` projection
`AdicCompletion I M →ₗ[R] M ⧸ J ^ n M`. -/
private noncomputable def evalPowSMulTopLe
    (hIJ : ∀ n : ℕ, ∃ m : ℕ, I ^ m • (⊤ : Submodule R M) ≤ J ^ n • ⊤) (n : ℕ) :
    AdicCompletion I M →ₗ[R] M ⧸ (J ^ n • ⊤ : Submodule R M) :=
  Submodule.factor (hIJ n).choose_spec ∘ₗ eval I M (hIJ n).choose

private lemma evalPowSMulTopLe_eq
    (hIJ : ∀ n : ℕ, ∃ m : ℕ, I ^ m • (⊤ : Submodule R M) ≤ J ^ n • ⊤) (n : ℕ)
    {m : ℕ} (hm : I ^ m • (⊤ : Submodule R M) ≤ J ^ n • ⊤) (x : AdicCompletion I M) :
    evalPowSMulTopLe hIJ n x = Submodule.factor hm (x.val m) := by
  let k := (hIJ n).choose
  rw [evalPowSMulTopLe, LinearMap.comp_apply, AdicCompletion.eval_apply,
    ← x.property (le_max_left k m), ← x.property (le_max_right k m)]
  simp only [AdicCompletion.transitionMap, Submodule.factorPow, Submodule.factor_comp_apply]

private lemma evalPowSMulTopLe_compat
    (hIJ : ∀ n : ℕ, ∃ m : ℕ, I ^ m • (⊤ : Submodule R M) ≤ J ^ n • ⊤)
    {m n : ℕ} (hmn : m ≤ n) :
    transitionMap J M hmn ∘ₗ evalPowSMulTopLe hIJ n = evalPowSMulTopLe hIJ m :=
  LinearMap.ext fun x ↦ by
    obtain ⟨k, hk⟩ := hIJ n
    have hkm : I ^ k • (⊤ : Submodule R M) ≤ J ^ m • ⊤ :=
      hk.trans (Submodule.smul_mono_left (Ideal.pow_le_pow_right hmn))
    simp only [LinearMap.comp_apply, evalPowSMulTopLe_eq hIJ n hk,
      evalPowSMulTopLe_eq hIJ m hkm,
      AdicCompletion.transitionMap, Submodule.factorPow, Submodule.factor_comp_apply]

/-- Functorial linear map between module adic completions when the `I`-adic filtration on `M` is
cofinal in the `J`-adic filtration on `M`. -/
noncomputable def linearMapOfPowSMulTopLe
    (hIJ : ∀ n : ℕ, ∃ m : ℕ, I ^ m • (⊤ : Submodule R M) ≤ J ^ n • ⊤) :
    AdicCompletion I M →ₗ[R] AdicCompletion J M :=
  lift J (evalPowSMulTopLe hIJ) (evalPowSMulTopLe_compat hIJ)

/-- The `n`-th coordinate of `linearMapOfPowSMulTopLe hIJ x` agrees with `Submodule.factor` from
any sufficiently deep coordinate of `x`. -/
theorem linearMapOfPowSMulTopLe_val
    (hIJ : ∀ n : ℕ, ∃ m : ℕ, I ^ m • (⊤ : Submodule R M) ≤ J ^ n • ⊤)
    {m n : ℕ} (hm : I ^ m • (⊤ : Submodule R M) ≤ J ^ n • ⊤) (x : AdicCompletion I M) :
    (linearMapOfPowSMulTopLe hIJ x).val n = Submodule.factor hm (x.val m) := by
  rw [linearMapOfPowSMulTopLe,
    AdicCompletion.eval_lift_apply J (evalPowSMulTopLe hIJ) (evalPowSMulTopLe_compat hIJ)]
  exact evalPowSMulTopLe_eq hIJ n hm x

/-- `linearMapOfPowSMulTopLe` commutes with `AdicCompletion.of`. -/
@[simp]
theorem linearMapOfPowSMulTopLe_of
    (hIJ : ∀ n : ℕ, ∃ m : ℕ, I ^ m • (⊤ : Submodule R M) ≤ J ^ n • ⊤) (m : M) :
    linearMapOfPowSMulTopLe hIJ (of I M m) = of J M m := by
  ext n
  obtain ⟨k, hk⟩ := hIJ n
  rw [linearMapOfPowSMulTopLe_val hIJ hk, of_apply, of_apply, Submodule.factor_mk]

/-- `linearMapOfPowSMulTopLe` composes functorially across chains of cofinal module filtrations. -/
theorem linearMapOfPowSMulTopLe_comp
    (hJL : ∀ n : ℕ, ∃ m : ℕ, J ^ m • (⊤ : Submodule R M) ≤ L ^ n • ⊤)
    (hIJ : ∀ n : ℕ, ∃ m : ℕ, I ^ m • (⊤ : Submodule R M) ≤ J ^ n • ⊤) :
    (linearMapOfPowSMulTopLe hJL : AdicCompletion J M →ₗ[R] AdicCompletion L M).comp
      (linearMapOfPowSMulTopLe hIJ) =
      linearMapOfPowSMulTopLe
        (fun n ↦ (hJL n).elim fun k hk ↦ (hIJ k).elim fun m hm ↦ ⟨m, hm.trans hk⟩) := by
  refine LinearMap.ext fun x ↦ ext fun n ↦ ?_
  obtain ⟨k₁, hk₁⟩ := hJL n
  obtain ⟨k₂, hk₂⟩ := hIJ k₁
  rw [LinearMap.comp_apply, linearMapOfPowSMulTopLe_val hJL hk₁,
    linearMapOfPowSMulTopLe_val hIJ hk₂,
    linearMapOfPowSMulTopLe_val _ (hk₂.trans hk₁), Submodule.factor_comp_apply]

/-- Pointwise form of `AdicCompletion.linearMapOfPowSMulTopLe_comp`. -/
@[simp]
theorem linearMapOfPowSMulTopLe_linearMapOfPowSMulTopLe
    (hJL : ∀ n : ℕ, ∃ m : ℕ, J ^ m • (⊤ : Submodule R M) ≤ L ^ n • ⊤)
    (hIJ : ∀ n : ℕ, ∃ m : ℕ, I ^ m • (⊤ : Submodule R M) ≤ J ^ n • ⊤)
    (x : AdicCompletion I M) :
    linearMapOfPowSMulTopLe hJL (linearMapOfPowSMulTopLe hIJ x) =
      linearMapOfPowSMulTopLe
        (fun n ↦ (hJL n).elim fun k hk ↦ (hIJ k).elim fun m hm ↦ ⟨m, hm.trans hk⟩) x :=
  LinearMap.congr_fun (linearMapOfPowSMulTopLe_comp hJL hIJ) x

/-- On a single ideal, `linearMapOfPowSMulTopLe` is the identity linear map. -/
@[simp]
theorem linearMapOfPowSMulTopLe_id
    (hII : ∀ n : ℕ, ∃ m : ℕ, I ^ m • (⊤ : Submodule R M) ≤ I ^ n • ⊤) :
    (linearMapOfPowSMulTopLe hII : AdicCompletion I M →ₗ[R] AdicCompletion I M) =
      LinearMap.id := by
  refine LinearMap.ext fun x ↦ ext fun n ↦ ?_
  rw [linearMapOfPowSMulTopLe_val hII (le_refl (I ^ n • (⊤ : Submodule R M))), LinearMap.id_apply]
  exact x.property le_rfl

/-- `linearMapOfPowSMulTopLe` is natural in the module argument. -/
theorem linearMapOfPowSMulTopLe_map {N : Type*} [AddCommGroup N] [Module R N]
    (hM : ∀ n : ℕ, ∃ m : ℕ, I ^ m • (⊤ : Submodule R M) ≤ J ^ n • ⊤)
    (hN : ∀ n : ℕ, ∃ m : ℕ, I ^ m • (⊤ : Submodule R N) ≤ J ^ n • ⊤)
    (f : M →ₗ[R] N) (x : AdicCompletion I M) :
    linearMapOfPowSMulTopLe hN (map I f x) = map J f (linearMapOfPowSMulTopLe hM x) := by
  ext n
  obtain ⟨k₁, hk₁⟩ := hM n
  obtain ⟨k₂, hk₂⟩ := hN n
  have hk₁' : I ^ max k₁ k₂ • (⊤ : Submodule R M) ≤ J ^ n • ⊤ :=
    (Submodule.smul_mono_left (Ideal.pow_le_pow_right (le_max_left k₁ k₂))).trans hk₁
  have hk₂' : I ^ max k₁ k₂ • (⊤ : Submodule R N) ≤ J ^ n • ⊤ :=
    (Submodule.smul_mono_left (Ideal.pow_le_pow_right (le_max_right k₁ k₂))).trans hk₂
  rw [linearMapOfPowSMulTopLe_val hN hk₂', map_val_apply, map_val_apply,
    linearMapOfPowSMulTopLe_val hM hk₁']
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (x.val (max k₁ k₂))
  rw [← hm, LinearMap.reduceModIdeal_apply, ← Submodule.mkQ_apply, Submodule.factor_mk,
    ← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply, Submodule.mkQ_apply,
    LinearMap.reduceModIdeal_apply]

/-- Two ideals with mutually cofinal filtrations on `M` have canonically `R`-linearly isomorphic
adic completions on `M`. -/
noncomputable def linearEquivOfPowSMulTopLe
    (hIJ : ∀ n : ℕ, ∃ m : ℕ, I ^ m • (⊤ : Submodule R M) ≤ J ^ n • ⊤)
    (hJI : ∀ n : ℕ, ∃ m : ℕ, J ^ m • (⊤ : Submodule R M) ≤ I ^ n • ⊤) :
    AdicCompletion I M ≃ₗ[R] AdicCompletion J M :=
  LinearEquiv.ofLinearMap (linearMapOfPowSMulTopLe hIJ) (linearMapOfPowSMulTopLe hJI)
    ((linearMapOfPowSMulTopLe_comp hIJ hJI).trans (linearMapOfPowSMulTopLe_id _))
    ((linearMapOfPowSMulTopLe_comp hJI hIJ).trans (linearMapOfPowSMulTopLe_id _))

/-- As a linear map, `linearEquivOfPowSMulTopLe` is `linearMapOfPowSMulTopLe`. -/
@[simp]
theorem toLinearMap_linearEquivOfPowSMulTopLe
    (hIJ : ∀ n : ℕ, ∃ m : ℕ, I ^ m • (⊤ : Submodule R M) ≤ J ^ n • ⊤)
    (hJI : ∀ n : ℕ, ∃ m : ℕ, J ^ m • (⊤ : Submodule R M) ≤ I ^ n • ⊤) :
    (linearEquivOfPowSMulTopLe (M := M) hIJ hJI : AdicCompletion I M →ₗ[R] AdicCompletion J M) =
      linearMapOfPowSMulTopLe hIJ := by
  rw [linearEquivOfPowSMulTopLe]
  exact LinearEquiv.toLinearMap_ofLinearMap _ _ _ _

/-- Applying `linearEquivOfPowSMulTopLe` agrees with `linearMapOfPowSMulTopLe`. -/
@[simp]
theorem linearEquivOfPowSMulTopLe_apply
    (hIJ : ∀ n : ℕ, ∃ m : ℕ, I ^ m • (⊤ : Submodule R M) ≤ J ^ n • ⊤)
    (hJI : ∀ n : ℕ, ∃ m : ℕ, J ^ m • (⊤ : Submodule R M) ≤ I ^ n • ⊤)
    (x : AdicCompletion I M) :
    linearEquivOfPowSMulTopLe hIJ hJI x = linearMapOfPowSMulTopLe hIJ x := by
  rw [linearEquivOfPowSMulTopLe, LinearEquiv.coe_ofLinearMap]

/-- On a single ideal, `linearEquivOfPowSMulTopLe` is the identity linear isomorphism. -/
@[simp]
theorem linearEquivOfPowSMulTopLe_refl
    (h₁ h₂ : ∀ n : ℕ, ∃ m : ℕ, I ^ m • (⊤ : Submodule R M) ≤ I ^ n • ⊤) :
    linearEquivOfPowSMulTopLe (M := M) h₁ h₂ = LinearEquiv.refl R _ := by
  ext x
  simp [linearMapOfPowSMulTopLe_id]

/-- Swapping the cofinality bounds gives the inverse of `linearEquivOfPowSMulTopLe`. -/
@[simp]
theorem linearEquivOfPowSMulTopLe_symm
    (hIJ : ∀ n : ℕ, ∃ m : ℕ, I ^ m • (⊤ : Submodule R M) ≤ J ^ n • ⊤)
    (hJI : ∀ n : ℕ, ∃ m : ℕ, J ^ m • (⊤ : Submodule R M) ≤ I ^ n • ⊤) :
    (linearEquivOfPowSMulTopLe (M := M) hIJ hJI).symm = linearEquivOfPowSMulTopLe hJI hIJ := by
  ext x
  simp [linearEquivOfPowSMulTopLe]

/-- Composing `linearEquivOfPowSMulTopLe` across a chain of three ideals gives
`linearEquivOfPowSMulTopLe` for the composite cofinality bounds. -/
@[simp]
theorem linearEquivOfPowSMulTopLe_trans
    (hIJ : ∀ n : ℕ, ∃ m : ℕ, I ^ m • (⊤ : Submodule R M) ≤ J ^ n • ⊤)
    (hJI : ∀ n : ℕ, ∃ m : ℕ, J ^ m • (⊤ : Submodule R M) ≤ I ^ n • ⊤)
    (hJL : ∀ n : ℕ, ∃ m : ℕ, J ^ m • (⊤ : Submodule R M) ≤ L ^ n • ⊤)
    (hLJ : ∀ n : ℕ, ∃ m : ℕ, L ^ m • (⊤ : Submodule R M) ≤ J ^ n • ⊤) :
    (linearEquivOfPowSMulTopLe (M := M) hIJ hJI).trans (linearEquivOfPowSMulTopLe hJL hLJ) =
      linearEquivOfPowSMulTopLe
        (fun n ↦ (hJL n).elim fun k hk ↦ (hIJ k).elim fun m hm ↦ ⟨m, hm.trans hk⟩)
        (fun n ↦ (hJI n).elim fun k hk ↦ (hLJ k).elim fun m hm ↦ ⟨m, hm.trans hk⟩) := by
  ext x
  simp

private lemma powSMulTopLe_of_exists_pow_le (hIJ : ∃ k : ℕ, I ^ k ≤ J) (n : ℕ) :
    ∃ m : ℕ, I ^ m • (⊤ : Submodule R M) ≤ J ^ n • ⊤ :=
  (Ideal.exists_pow_le_pow hIJ n).elim fun m hm ↦ ⟨m, Submodule.smul_mono_left hm⟩

/-- Functorial linear map between module adic completions when a power of `I` lies in `J`. -/
noncomputable def linearMapOfPowLe (hIJ : ∃ k : ℕ, I ^ k ≤ J) :
    AdicCompletion I M →ₗ[R] AdicCompletion J M :=
  linearMapOfPowSMulTopLe (powSMulTopLe_of_exists_pow_le hIJ)

/-- The `n`-th coordinate of `linearMapOfPowLe hIJ x` agrees with `Submodule.factor` from any
sufficiently deep coordinate of `x`. -/
theorem linearMapOfPowLe_val (hIJ : ∃ k : ℕ, I ^ k ≤ J) {m n : ℕ} (hm : I ^ m ≤ J ^ n)
    (x : AdicCompletion I M) :
    (linearMapOfPowLe hIJ x).val n = Submodule.factor (Submodule.smul_mono_left hm) (x.val m) :=
  linearMapOfPowSMulTopLe_val (powSMulTopLe_of_exists_pow_le hIJ) (Submodule.smul_mono_left hm) x

/-- `linearMapOfPowLe` commutes with `AdicCompletion.of`. -/
@[simp]
theorem linearMapOfPowLe_of (hIJ : ∃ k : ℕ, I ^ k ≤ J) (m : M) :
    linearMapOfPowLe hIJ (of I M m) = of J M m :=
  linearMapOfPowSMulTopLe_of (powSMulTopLe_of_exists_pow_le hIJ) m

/-- `linearMapOfPowLe` composes functorially across chains of cofinal ideals. -/
theorem linearMapOfPowLe_comp (hJL : ∃ k : ℕ, J ^ k ≤ L) (hIJ : ∃ k : ℕ, I ^ k ≤ J) :
    (linearMapOfPowLe hJL : AdicCompletion J M →ₗ[R] AdicCompletion L M).comp
      (linearMapOfPowLe hIJ) = linearMapOfPowLe (Ideal.exists_pow_le_trans hIJ hJL) :=
  linearMapOfPowSMulTopLe_comp
    (powSMulTopLe_of_exists_pow_le hJL) (powSMulTopLe_of_exists_pow_le hIJ)

/-- Pointwise form of `AdicCompletion.linearMapOfPowLe_comp`. -/
@[simp]
theorem linearMapOfPowLe_linearMapOfPowLe (hJL : ∃ k : ℕ, J ^ k ≤ L) (hIJ : ∃ k : ℕ, I ^ k ≤ J)
    (x : AdicCompletion I M) :
    linearMapOfPowLe hJL (linearMapOfPowLe hIJ x) =
      linearMapOfPowLe (Ideal.exists_pow_le_trans hIJ hJL) x :=
  LinearMap.congr_fun (linearMapOfPowLe_comp hJL hIJ) x

/-- On a single ideal, `linearMapOfPowLe` is the identity linear map. -/
@[simp]
theorem linearMapOfPowLe_id (hII : ∃ k : ℕ, I ^ k ≤ I) :
    (linearMapOfPowLe hII : AdicCompletion I M →ₗ[R] AdicCompletion I M) = LinearMap.id :=
  linearMapOfPowSMulTopLe_id (powSMulTopLe_of_exists_pow_le hII)

/-- `linearMapOfPowLe` is natural in the module argument. -/
theorem linearMapOfPowLe_map {N : Type*} [AddCommGroup N] [Module R N]
    (hIJ : ∃ k : ℕ, I ^ k ≤ J) (f : M →ₗ[R] N) (x : AdicCompletion I M) :
    linearMapOfPowLe hIJ (map I f x) = map J f (linearMapOfPowLe hIJ x) :=
  linearMapOfPowSMulTopLe_map
    (powSMulTopLe_of_exists_pow_le hIJ) (powSMulTopLe_of_exists_pow_le hIJ) f x

/-- For `M = R`, `linearMapOfPowLe` agrees with `ofPowLe`. -/
@[simp]
theorem linearMapOfPowLe_eq_ofPowLe (hIJ : ∃ k : ℕ, I ^ k ≤ J) (x : AdicCompletion I R) :
    linearMapOfPowLe hIJ x = ofPowLe hIJ x := by
  refine ext_evalₐ fun n ↦ ?_
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_pow hIJ n
  rw [evalₐ_ofPowLe, toQuotient_eq I _ hk, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, ← factor_eval_eq_evalₐ J _ (le_of_eq (Ideal.mul_top _)),
    ← factor_eval_eq_evalₐ I x (le_of_eq (Ideal.mul_top _)), eval_apply, eval_apply,
    linearMapOfPowLe_val hIJ hk, ← Submodule.factor_eq_factor hk,
    Submodule.factor_comp_apply, Submodule.factor_comp_apply]

/-- As an `R`-linear map, `ofPowLe` equals `linearMapOfPowLe`. -/
@[simp]
theorem toLinearMap_ofPowLe (hIJ : ∃ k : ℕ, I ^ k ≤ J) :
    (ofPowLe hIJ).toLinearMap = linearMapOfPowLe (M := R) hIJ :=
  LinearMap.ext fun x ↦ (linearMapOfPowLe_eq_ofPowLe hIJ x).symm

/-- Two ideals with mutually cofinal powers have canonically `R`-linearly isomorphic adic
completions on every `R`-module `M`. -/
noncomputable def linearEquivOfPowLe (hIJ : ∃ k : ℕ, I ^ k ≤ J) (hJI : ∃ k : ℕ, J ^ k ≤ I) :
    AdicCompletion I M ≃ₗ[R] AdicCompletion J M :=
  linearEquivOfPowSMulTopLe
    (powSMulTopLe_of_exists_pow_le hIJ) (powSMulTopLe_of_exists_pow_le hJI)

/-- As a linear map, `linearEquivOfPowLe` is `linearMapOfPowLe`. -/
@[simp]
theorem toLinearMap_linearEquivOfPowLe (hIJ : ∃ k : ℕ, I ^ k ≤ J) (hJI : ∃ k : ℕ, J ^ k ≤ I) :
    (linearEquivOfPowLe (M := M) hIJ hJI : AdicCompletion I M →ₗ[R] AdicCompletion J M) =
      linearMapOfPowLe hIJ :=
  toLinearMap_linearEquivOfPowSMulTopLe
    (powSMulTopLe_of_exists_pow_le hIJ) (powSMulTopLe_of_exists_pow_le hJI)

/-- Applying `linearEquivOfPowLe` agrees with `linearMapOfPowLe`. -/
@[simp]
theorem linearEquivOfPowLe_apply (hIJ : ∃ k : ℕ, I ^ k ≤ J) (hJI : ∃ k : ℕ, J ^ k ≤ I)
    (x : AdicCompletion I M) :
    linearEquivOfPowLe hIJ hJI x = linearMapOfPowLe hIJ x :=
  linearEquivOfPowSMulTopLe_apply
    (powSMulTopLe_of_exists_pow_le hIJ) (powSMulTopLe_of_exists_pow_le hJI) x

/-- On a single ideal, `linearEquivOfPowLe` is the identity linear isomorphism. -/
@[simp]
theorem linearEquivOfPowLe_refl (h₁ h₂ : ∃ k : ℕ, I ^ k ≤ I) :
    linearEquivOfPowLe (M := M) h₁ h₂ = LinearEquiv.refl R _ :=
  linearEquivOfPowSMulTopLe_refl
    (powSMulTopLe_of_exists_pow_le h₁) (powSMulTopLe_of_exists_pow_le h₂)

/-- Swapping the cofinality bounds gives the inverse of `linearEquivOfPowLe`. -/
@[simp]
theorem linearEquivOfPowLe_symm (hIJ : ∃ k : ℕ, I ^ k ≤ J) (hJI : ∃ k : ℕ, J ^ k ≤ I) :
    (linearEquivOfPowLe (M := M) hIJ hJI).symm = linearEquivOfPowLe hJI hIJ :=
  linearEquivOfPowSMulTopLe_symm
    (powSMulTopLe_of_exists_pow_le hIJ) (powSMulTopLe_of_exists_pow_le hJI)

/-- Composing `linearEquivOfPowLe` across a chain of three ideals gives `linearEquivOfPowLe` for
the composite cofinality bounds. -/
@[simp]
theorem linearEquivOfPowLe_trans (hIJ : ∃ k : ℕ, I ^ k ≤ J) (hJI : ∃ k : ℕ, J ^ k ≤ I)
    (hJL : ∃ k : ℕ, J ^ k ≤ L) (hLJ : ∃ k : ℕ, L ^ k ≤ J) :
    (linearEquivOfPowLe (M := M) hIJ hJI).trans (linearEquivOfPowLe hJL hLJ) =
      linearEquivOfPowLe (Ideal.exists_pow_le_trans hIJ hJL)
        (Ideal.exists_pow_le_trans hLJ hJI) :=
  linearEquivOfPowSMulTopLe_trans
    (powSMulTopLe_of_exists_pow_le hIJ) (powSMulTopLe_of_exists_pow_le hJI)
    (powSMulTopLe_of_exists_pow_le hJL) (powSMulTopLe_of_exists_pow_le hLJ)

/-- As an `R`-linear equivalence, `equivOfPowLe` equals `linearEquivOfPowLe`. -/
@[simp]
theorem toLinearEquiv_equivOfPowLe (hIJ : ∃ k : ℕ, I ^ k ≤ J) (hJI : ∃ k : ℕ, J ^ k ≤ I) :
    (equivOfPowLe hIJ hJI).toLinearEquiv = linearEquivOfPowLe (M := R) hIJ hJI :=
  LinearEquiv.ext fun x ↦ by
    rw [AlgEquiv.toLinearEquiv_apply, equivOfPowLe_apply, linearEquivOfPowLe_apply,
      linearMapOfPowLe_eq_ofPowLe]

/-- Two ideals with the same action `I • ⊤ = J • ⊤` on a module `M` have canonically
`R`-linearly isomorphic adic completions on `M`. -/
noncomputable def linearEquivOfSMulTopEq
    (h : I • (⊤ : Submodule R M) = J • (⊤ : Submodule R M)) :
    AdicCompletion I M ≃ₗ[R] AdicCompletion J M :=
  linearEquivOfPowSMulTopLe
    (fun n ↦ ⟨n, ((Commute.all I J).pow_smul_eq_pow_smul h n).le⟩)
    (fun n ↦ ⟨n, ((Commute.all I J).pow_smul_eq_pow_smul h n).ge⟩)

/-- The `n`-th coordinate of `linearEquivOfSMulTopEq h x` is the transport of `x.val n` along
`Submodule.quotEquivOfEq`. -/
@[simp]
theorem linearEquivOfSMulTopEq_val
    (h : I • (⊤ : Submodule R M) = J • (⊤ : Submodule R M))
    (x : AdicCompletion I M) (n : ℕ) :
    (linearEquivOfSMulTopEq h x).val n =
      Submodule.quotEquivOfEq (I ^ n • (⊤ : Submodule R M)) (J ^ n • ⊤)
        ((Commute.all I J).pow_smul_eq_pow_smul h n) (x.val n) := by
  rw [linearEquivOfSMulTopEq, linearEquivOfPowSMulTopLe_apply,
    linearMapOfPowSMulTopLe_val _ ((Commute.all I J).pow_smul_eq_pow_smul h n).le]
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  rw [← ha, ← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.quotEquivOfEq_mk]

/-- `linearEquivOfSMulTopEq` commutes with `AdicCompletion.of`. -/
@[simp]
theorem linearEquivOfSMulTopEq_of
    (h : I • (⊤ : Submodule R M) = J • (⊤ : Submodule R M)) (m : M) :
    linearEquivOfSMulTopEq h (of I M m) = of J M m :=
  AdicCompletion.ext fun n ↦ by
    rw [linearEquivOfSMulTopEq_val, of_apply, of_apply, Submodule.mkQ_apply,
      Submodule.mkQ_apply, Submodule.quotEquivOfEq_mk]

/-- The inverse of `linearEquivOfSMulTopEq h` is `linearEquivOfSMulTopEq h.symm`. -/
@[simp]
theorem linearEquivOfSMulTopEq_symm
    (h : I • (⊤ : Submodule R M) = J • (⊤ : Submodule R M)) :
    (linearEquivOfSMulTopEq h).symm = linearEquivOfSMulTopEq h.symm :=
  linearEquivOfPowSMulTopLe_symm _ _

end ModulePowLe

end AdicCompletion
