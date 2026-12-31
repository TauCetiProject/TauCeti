/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.RingTheory.GlobalDimension
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Ring.Shrink
import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Homology.Ext.Map.DegreeZero
import TauCeti.Algebra.Homology.Ext.Map.Descent
import TauCeti.Algebra.Homology.Ext.Map.Injective
import TauCeti.Algebra.Homology.Ext.Retract

/-!
# Projective and idempotent two-sided ideals: projective dimension and Ext

Let `A` be a ring, `J` a two-sided ideal of `A`, and `B = A ⧸ J`. Viewing `B`-modules as
`A`-modules via restriction of scalars along `TwoSidedIdeal.Quotient.mkRingHom J`, we establish
the homological properties of projective and idempotent two-sided ideals from the appendix of
Dlab and Ringel's *Quasi-hereditary algebras* (translated to left modules):

1. If `J` is projective as a left `A`-module, every projective `B`-module has projective dimension
   at most `1` over `A`, and every `B`-module `X` satisfies `pd_A X ≤ pd_B X + 1`
   (`TwoSidedIdeal.projectiveDimension_restrictScalars_le`).
2. `J` is idempotent (`J² = J`) if and only if `Hom_A(J, X) = 0` for every `B`-module `X`
   (`TwoSidedIdeal.asIdeal_mul_self_iff_forall_subsingleton_linearMap`), and when `J` is projective
   as a left `A`-module, it suffices to test `X = B`
   (`TwoSidedIdeal.asIdeal_mul_self_iff_subsingleton_linearMap_quotient`).
3. If `J² = J` and `J` is projective as a left `A`-module, restriction of scalars induces an
   additive isomorphism `Ext_B^n(X, Y) ≃+ Ext_A^n(X, Y)` for all `B`-modules `X, Y` and all `n`
   (`TwoSidedIdeal.extRestrictScalarsAddEquiv`).
4. Consequently, for a projective idempotent two-sided ideal `J`, every `B`-module `X` satisfies
   `pd_B X ≤ pd_A X` (`TwoSidedIdeal.projectiveDimension_le_restrictScalars`), and the global
   dimension does not increase on passing to the quotient: `gldim (A ⧸ J) ≤ gldim A`
   (`TwoSidedIdeal.globalDimension_quotient_le`).

No finiteness, commutativity, or semiprimary hypothesis is required on `A`.

## References

* V. Dlab and C. M. Ringel,
  [*Quasi-hereditary algebras*](https://noah.nrw/ubbihs/download/pdf/5107513),
  Illinois J. Math. 33 (1989), 280–291, Appendix: Heredity ideals, Statements 1–4, pp. 284–286
  (translated from right modules to left modules).
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TauCeti

namespace TwoSidedIdeal

universe u v w w'

variable {A : Type u} [Ring A] (J : TwoSidedIdeal A)

/-! ### Auxiliary presentations -/

/-- Canonical surjection `Shrink A → Shrink (A ⧸ J)` as an `A`-linear map into the restriction of
scalars of `Shrink (A ⧸ J)`. -/
private noncomputable def shrinkQuotientMkLinearMap [Small.{v} A] :
    haveI : Small.{v} (A ⧸ J) := small_of_surjective (Quotient.mk_surjective J)
    Shrink.{v} A →ₗ[A]
      (ModuleCat.restrictScalars.{v} (Quotient.mkRingHom J)).obj
        (ModuleCat.of (A ⧸ J) (Shrink.{v} (A ⧸ J))) := by
  haveI : Small.{v} (A ⧸ J) := small_of_surjective (Quotient.mk_surjective J)
  let eA := Shrink.linearEquiv.{v} A A
  let eB := Shrink.linearEquiv.{v} (A ⧸ J) (A ⧸ J)
  exact
    { toFun x := (eB.symm (Quotient.mkRingHom J (eA x)) : Shrink.{v} (A ⧸ J))
      map_add' x y := by
        rw [map_add, map_add, map_add]
        rfl
      map_smul' a x := by
        rw [RingHom.id_apply, map_smul, smul_eq_mul, map_mul, ← smul_eq_mul, map_smul]
        rfl }

private lemma shrinkQuotientMkLinearMap_apply [Small.{v} A] (x : Shrink.{v} A) :
    haveI : Small.{v} (A ⧸ J) := small_of_surjective (Quotient.mk_surjective J)
    (Quotient.mkRingHom J).restrictScalarsSemilinearMap
      (ModuleCat.of (A ⧸ J) (Shrink.{v} (A ⧸ J))) (shrinkQuotientMkLinearMap.{u, v} J x) =
      (Shrink.linearEquiv.{v} (A ⧸ J) (A ⧸ J)).symm
        (Quotient.mkRingHom J (Shrink.linearEquiv.{v} A A x)) := by
  rw [RingHom.restrictScalarsSemilinearMap_apply]
  rfl

private lemma shrinkQuotientMkLinearMap_surjective [Small.{v} A] :
    Function.Surjective (shrinkQuotientMkLinearMap.{u, v} J) := by
  have : Small.{v} (A ⧸ J) := small_of_surjective (Quotient.mk_surjective J)
  intro y
  let eA := Shrink.linearEquiv.{v} A A
  let eB := Shrink.linearEquiv.{v} (A ⧸ J) (A ⧸ J)
  let M := ModuleCat.of (A ⧸ J) (Shrink.{v} (A ⧸ J))
  let r := (Quotient.mkRingHom J).restrictScalarsSemilinearMap M
  obtain ⟨a, ha⟩ := Quotient.mk_surjective J (eB (r y))
  refine ⟨eA.symm a, ?_⟩
  have h1 : r (shrinkQuotientMkLinearMap.{u, v} J (eA.symm a)) = r y := by
    rw [shrinkQuotientMkLinearMap_apply, eA.apply_symm_apply, Quotient.coe_mkRingHom, ha,
      eB.symm_apply_apply]
  exact ((Quotient.mkRingHom J).restrictScalarsSemilinearMap_apply M _).symm.trans
    (h1.trans ((Quotient.mkRingHom J).restrictScalarsSemilinearMap_apply M y))

private noncomputable def kerShrinkQuotientMkLinearEquiv [Small.{v} A] :
    LinearMap.ker (shrinkQuotientMkLinearMap.{u, v} J) ≃ₗ[A] J := by
  haveI : Small.{v} (A ⧸ J) := small_of_surjective (Quotient.mk_surjective J)
  let eA := Shrink.linearEquiv.{v} A A
  let eB := Shrink.linearEquiv.{v} (A ⧸ J) (A ⧸ J)
  let M := ModuleCat.of (A ⧸ J) (Shrink.{v} (A ⧸ J))
  let r := (Quotient.mkRingHom J).restrictScalarsSemilinearMap M
  have hmap : (LinearMap.ker (shrinkQuotientMkLinearMap.{u, v} J)).map eA.toLinearMap =
      J.asIdeal := by
    ext a
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' := congrArg r hx
      rw [shrinkQuotientMkLinearMap_apply, map_zero, map_eq_zero_iff _ eB.symm.injective,
        Quotient.coe_mkRingHom, Quotient.eq_zero_iff_mem] at hx'
      exact mem_asIdeal.mpr hx'
    · intro ha
      refine ⟨eA.symm a, ?_, eA.apply_symm_apply a⟩
      have h0 : r (shrinkQuotientMkLinearMap.{u, v} J (eA.symm a)) = 0 := by
        rw [shrinkQuotientMkLinearMap_apply, eA.apply_symm_apply, Quotient.coe_mkRingHom,
          Quotient.eq_zero_iff_mem.mpr (mem_asIdeal.mp ha), map_zero]
      exact ((Quotient.mkRingHom J).restrictScalarsSemilinearMap_apply M _).symm.trans h0
  exact ((eA.submoduleMap (LinearMap.ker (shrinkQuotientMkLinearMap.{u, v} J))).trans
    (LinearEquiv.ofEq _ _ hmap)).trans J.asIdealLinearEquiv.symm

/-! ### Statement 1: Projective dimension under restriction of scalars -/

section Projective

variable [Module.Projective A J]

/-- If `J` is projective as a left `A`-module, then `Shrink (A ⧸ J)` has projective dimension at
most `1` as a left `A`-module. -/
private lemma hasProjectiveDimensionLE_one_restrictScalars_regular [Small.{v} A] :
    haveI : Small.{v} (A ⧸ J) := small_of_surjective (Quotient.mk_surjective J)
    HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars.{v} (Quotient.mkRingHom J)).obj
        (ModuleCat.of (A ⧸ J) (Shrink.{v} (A ⧸ J)))) 1 := by
  have : Small.{v} (A ⧸ J) := small_of_surjective (Quotient.mk_surjective J)
  have : Module.Projective A (Shrink.{v} A) := .of_equiv (Shrink.linearEquiv.{v} A A).symm
  have : Module.Projective A (LinearMap.ker (shrinkQuotientMkLinearMap.{u, v} J)) :=
    .of_equiv (kerShrinkQuotientMkLinearEquiv.{u, v} J).symm
  rw [(shrinkQuotientMkLinearMap.{u, v} J).hasProjectiveDimensionLE_succ_iff_ker
    (shrinkQuotientMkLinearMap_surjective.{u, v} J) 0]
  exact (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance

/-- If `J` is projective as a left `A`-module, then every projective `(A ⧸ J)`-module has
projective dimension at most `1` as a left `A`-module. -/
theorem hasProjectiveDimensionLE_one_restrictScalars_of_projective [Small.{v} A]
    (P : ModuleCat.{v} (A ⧸ J)) [Projective P] :
    HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars.{v} (Quotient.mkRingHom J)).obj P) 1 := by
  have : Small.{v} (A ⧸ J) := small_of_surjective (Quotient.mk_surjective J)
  let F := ModuleCat.restrictScalars.{v} (Quotient.mkRingHom J)
  obtain ⟨c, ⟨hc⟩, ⟨ret⟩⟩ := ModuleCat.exists_retract_coproduct_shrink P
  have hB : HasProjectiveDimensionLE (F.obj (ModuleCat.of (A ⧸ J) (Shrink.{v} (A ⧸ J)))) 1 :=
    hasProjectiveDimensionLE_one_restrictScalars_regular J
  have hcF : HasProjectiveDimensionLT (F.obj c.pt) 2 :=
    hasProjectiveDimensionLT_of_isColimit_cofan
      (isColimitCofanMkObjOfIsColimit F _ c.inj hc) 2 fun _ ↦ hB
  exact (ret.map F).hasProjectiveDimensionLT 2

/-- **Dlab–Ringel Appendix, Statement 1 (bound form).** If `J` is projective as a left `A`-module
and an `(A ⧸ J)`-module `X` has projective dimension at most `n`, then `X` has projective dimension
at most `n + 1` as a left `A`-module. -/
theorem hasProjectiveDimensionLE_restrictScalars [Small.{v} A] (n : ℕ)
    (X : ModuleCat.{v} (A ⧸ J)) [HasProjectiveDimensionLE X n] :
    HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars.{v} (Quotient.mkRingHom J)).obj X) (n + 1) := by
  have : Small.{v} (A ⧸ J) := small_of_surjective (Quotient.mk_surjective J)
  induction n generalizing X with
  | zero =>
    have : Projective X := projective_iff_hasProjectiveDimensionLT_one.mpr ‹_›
    exact hasProjectiveDimensionLE_one_restrictScalars_of_projective J X
  | succ n ih =>
    let F := ModuleCat.restrictScalars.{v} (Quotient.mkRingHom J)
    have hS := X.shortExact_projectiveShortComplex
    have : HasProjectiveDimensionLE X.projectiveShortComplex.X₁ n :=
      hS.hasProjectiveDimensionLT_X₁ (n + 1) inferInstance ‹_›
    have hP : HasProjectiveDimensionLT (F.obj X.projectiveShortComplex.X₂) 2 :=
      hasProjectiveDimensionLE_one_restrictScalars_of_projective J X.projectiveShortComplex.X₂
    have hP' : HasProjectiveDimensionLT (X.projectiveShortComplex.map F).X₂ (n + 3) :=
      hasProjectiveDimensionLT_of_ge (F.obj X.projectiveShortComplex.X₂) 2 (n + 3) (by omega)
    exact (hS.map_of_exact F).hasProjectiveDimensionLT_X₃ (n + 2) (ih _) hP'

/-- **Dlab–Ringel Appendix, Statement 1.** If `J` is projective as a left `A`-module, then every
`(A ⧸ J)`-module `X` satisfies `pd_A X ≤ pd_{A ⧸ J} X + 1`. -/
theorem projectiveDimension_restrictScalars_le [Small.{v} A] (X : ModuleCat.{v} (A ⧸ J)) :
    projectiveDimension ((ModuleCat.restrictScalars.{v} (Quotient.mkRingHom J)).obj X) ≤
      projectiveDimension X + 1 := by
  let F := ModuleCat.restrictScalars.{v} (Quotient.mkRingHom J)
  induction h : projectiveDimension X using WithBot.recBotCoe with
  | bot =>
    have hX : IsZero X := (projectiveDimension_eq_bot_iff X).mp h
    have hFX : IsZero (F.obj X) := F.map_isZero hX
    rw [(projectiveDimension_eq_bot_iff (F.obj X)).mpr hFX]
    exact bot_le
  | coe d =>
    induction d with
    | top =>
      rw [WithBot.coe_top]
      exact le_top
    | coe n =>
      have : HasProjectiveDimensionLE X n := (projectiveDimension_le_iff X n).mp h.le
      have := hasProjectiveDimensionLE_restrictScalars J n X
      have hle : projectiveDimension (F.obj X) ≤ ((n + 1 : ℕ) : WithBot ℕ∞) :=
        (projectiveDimension_le_iff (F.obj X) (n + 1)).mpr this
      exact_mod_cast hle

end Projective

/-! ### Statement 2: Idempotence and vanishing of `Hom_A(J, -)` on `(A ⧸ J)`-modules -/

/-- If `J` is idempotent (`J² = J`), then every `A`-linear map from `J` into a module annihilated
by `J` is zero. -/
theorem linearMap_eq_zero_of_mul_self_eq (hJ : J.asIdeal * J.asIdeal = J.asIdeal)
    {X : Type*} [AddCommGroup X] [Module A X] (hX : ∀ a ∈ J, ∀ x : X, a • x = 0)
    (f : J →ₗ[A] X) : f = 0 := by
  let g : J.asIdeal →ₗ[A] X := f.comp J.asIdealLinearEquiv.symm.toLinearMap
  have hle : J.asIdeal * J.asIdeal ≤ (LinearMap.ker g).map J.asIdeal.subtype := by
    rw [Submodule.mul_le]
    intro a ha b hb
    refine ⟨⟨a * b, J.asIdeal.mul_mem_left a hb⟩, ?_, rfl⟩
    have hsmul : (⟨a * b, J.asIdeal.mul_mem_left a hb⟩ : J.asIdeal) = a • ⟨b, hb⟩ :=
      Subtype.ext rfl
    rw [SetLike.mem_coe, LinearMap.mem_ker, hsmul, map_smul]
    exact hX a (mem_asIdeal.mp ha) _
  ext ⟨x, hx⟩
  obtain ⟨⟨y, hy⟩, hgy, hyx⟩ := hle (hJ.symm ▸ mem_asIdeal.mpr hx)
  have heq : J.asIdealLinearEquiv.symm ⟨y, hy⟩ = ⟨x, hx⟩ :=
    Subtype.ext ((J.coe_asIdealLinearEquiv_symm_apply ⟨y, hy⟩).trans hyx)
  simpa [g, heq] using LinearMap.mem_ker.mp hgy

/-- **Dlab–Ringel Appendix, Statement 2 (first part).** A two-sided ideal `J` is idempotent if and
only if every `A`-linear map from `J` into every `(A ⧸ J)`-module is zero. -/
theorem asIdeal_mul_self_iff_forall_subsingleton_linearMap :
    J.asIdeal * J.asIdeal = J.asIdeal ↔
      ∀ (X : ModuleCat.{u} (A ⧸ J)),
        Subsingleton (J →ₗ[A] (ModuleCat.restrictScalars.{u} (Quotient.mkRingHom J)).obj X) := by
  constructor
  · intro hJ X
    refine subsingleton_of_forall_eq 0 fun f ↦
      linearMap_eq_zero_of_mul_self_eq J hJ (fun a ha x ↦ ?_) f
    exact ModuleCat.restrictScalars.smul_eq_zero_of_map_eq_zero (f := Quotient.mkRingHom J)
      ((Quotient.coe_mkRingHom J ▸ Quotient.eq_zero_iff_mem.mpr ha)) x
  · intro h
    refine le_antisymm Ideal.mul_le_right ?_
    let K : Submodule A J.asIdeal := J.asIdeal • (⊤ : Submodule A J.asIdeal)
    let Q := J.asIdeal ⧸ K
    let ψ := Quotient.lift J (Ideal.Quotient.mk J.asIdeal).toNonUnitalRingHom
      (fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (mem_asIdeal.mpr ha))
    let φ : A ⧸ J →+* A ⧸ J.asIdeal :=
      { toFun := ψ
        map_zero' := map_zero ψ
        map_one' := by
          rw [← Quotient.mk_one J]
          exact (Quotient.lift_mk J _ _ (1 : A)).trans (map_one (Ideal.Quotient.mk J.asIdeal))
        map_add' := map_add ψ
        map_mul' := map_mul ψ }
    let : Module (A ⧸ J) Q := Module.compHom Q φ
    let X := ModuleCat.of (A ⧸ J) Q
    let f : J →ₗ[A] (ModuleCat.restrictScalars.{u} (Quotient.mkRingHom J)).obj X :=
      { toFun x := (Submodule.Quotient.mk (J.asIdealLinearEquiv x) : Q)
        map_add' x y := by rw [map_add, Submodule.Quotient.mk_add]; rfl
        map_smul' a x := by
          let y : (ModuleCat.restrictScalars.{u} (Quotient.mkRingHom J)).obj X :=
            (Submodule.Quotient.mk (J.asIdealLinearEquiv x) : Q)
          refine Eq.trans ?_
            (ModuleCat.restrictScalars.smul_def (Quotient.mkRingHom J) a y).symm
          have hφ : φ (Quotient.mkRingHom J a) = Ideal.Quotient.mk J.asIdeal a := by
            rw [Quotient.coe_mkRingHom]
            exact Quotient.lift_mk J _ _ a
          rw [map_smul]
          exact (Module.Quotient.mk_smul_mk (I := J.asIdeal) (M := J.asIdeal) a
            (J.asIdealLinearEquiv x)).symm.trans (congrArg (· • _) hφ.symm) }
    have hf : f = 0 := (h X).elim f 0
    intro x hx
    have hfx : Submodule.Quotient.mk (p := K) (J.asIdealLinearEquiv ⟨x, mem_asIdeal.mp hx⟩) = 0 :=
      LinearMap.congr_fun hf ⟨x, mem_asIdeal.mp hx⟩
    have hmem : (J.asIdealLinearEquiv ⟨x, mem_asIdeal.mp hx⟩ : A) ∈ K.map J.asIdeal.subtype :=
      Submodule.mem_map_of_mem ((Submodule.Quotient.mk_eq_zero K).mp hfx)
    rw [J.coe_asIdealLinearEquiv_apply, Submodule.map_smul'', Submodule.map_subtype_top,
      smul_eq_mul] at hmem
    exact hmem

/-- **Dlab–Ringel Appendix, Statement 2 (second part).** When `J` is projective as a left
`A`-module, `J` is idempotent if and only if every `A`-linear map `J → A ⧸ J` is zero. -/
theorem asIdeal_mul_self_iff_subsingleton_linearMap_quotient [Module.Projective A J] :
    J.asIdeal * J.asIdeal = J.asIdeal ↔
      Subsingleton (J →ₗ[A]
        (ModuleCat.restrictScalars.{u} (Quotient.mkRingHom J)).obj
          (ModuleCat.of (A ⧸ J) (A ⧸ J))) := by
  rw [asIdeal_mul_self_iff_forall_subsingleton_linearMap]
  refine ⟨fun h ↦ h (ModuleCat.of (A ⧸ J) (A ⧸ J)), fun hB X ↦ ?_⟩
  refine subsingleton_of_forall_eq 0 fun f ↦ ?_
  let F := ModuleCat.restrictScalars.{u} (Quotient.mkRingHom J)
  let π : (X →₀ (A ⧸ J)) →ₗ[A ⧸ J] X := Finsupp.linearCombination (A ⧸ J) id
  have hπ : Function.Surjective π := fun x ↦ ⟨Finsupp.single x 1, by simp [π]⟩
  let πA : F.obj (ModuleCat.of (A ⧸ J) (X →₀ (A ⧸ J))) →ₗ[A] F.obj X :=
    (F.map (ModuleCat.ofHom π)).hom
  obtain ⟨g, hg⟩ := Module.projective_lifting_property πA f hπ
  have hg₀ : g = 0 := by
    ext j
    apply Finsupp.ext
    intro x
    let proj : F.obj (ModuleCat.of (A ⧸ J) (X →₀ (A ⧸ J))) →ₗ[A]
        F.obj (ModuleCat.of (A ⧸ J) (A ⧸ J)) :=
      (F.map (ModuleCat.ofHom (FunLike.evalLinearMap (A ⧸ J) (X →₀ (A ⧸ J)) x))).hom
    have hcomp : proj.comp g = 0 := hB.elim _ 0
    exact LinearMap.congr_fun hcomp j
  rw [← hg, hg₀, LinearMap.comp_zero]

/-! ### Statement 3: Isomorphism on `Ext` in all degrees -/

section IdempotentProjective

variable [Module.Projective A J]

private lemma subsingleton_ext_restrictScalars_regular [Small.{v} A]
    (hJ : J.asIdeal * J.asIdeal = J.asIdeal) [HasExt.{w'} (ModuleCat.{v} A)]
    (Y : ModuleCat.{v} (A ⧸ J)) (n : ℕ) :
    haveI : Small.{v} (A ⧸ J) := small_of_surjective (Quotient.mk_surjective J)
    Subsingleton (Ext.{w'}
      ((ModuleCat.restrictScalars.{v} (Quotient.mkRingHom J)).obj
        (ModuleCat.of (A ⧸ J) (Shrink.{v} (A ⧸ J))))
      ((ModuleCat.restrictScalars.{v} (Quotient.mkRingHom J)).obj Y) (n + 1)) := by
  have : Small.{v} (A ⧸ J) := small_of_surjective (Quotient.mk_surjective J)
  let F := ModuleCat.restrictScalars.{v} (Quotient.mkRingHom J)
  cases n with
  | zero =>
    have : Module.Projective A (Shrink.{v} A) := .of_equiv (Shrink.linearEquiv.{v} A A).symm
    let q := shrinkQuotientMkLinearMap.{u, v} J
    have hS : q.shortComplexKer.ShortExact :=
      q.shortExact_shortComplexKer (shrinkQuotientMkLinearMap_surjective.{u, v} J)
    refine subsingleton_of_forall_eq 0 fun e ↦ ?_
    have hzero : (Ext.mk₀ q.shortComplexKer.g).comp e (zero_add 1) = 0 :=
      Ext.eq_zero_of_projective _
    obtain ⟨α, rfl⟩ := Ext.contravariant_sequence_exact₃ hS (F.obj Y) e hzero (n₀ := 0) rfl
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 α
    have hg : g = 0 := by
      have hlin : g.hom.comp (kerShrinkQuotientMkLinearEquiv.{u, v} J).symm.toLinearMap = 0 :=
        linearMap_eq_zero_of_mul_self_eq J hJ (fun a ha y ↦
          ModuleCat.restrictScalars.smul_eq_zero_of_map_eq_zero (f := Quotient.mkRingHom J)
            ((Quotient.coe_mkRingHom J ▸ Quotient.eq_zero_iff_mem.mpr ha)) y) _
      ext x
      have hx := LinearMap.congr_fun hlin (kerShrinkQuotientMkLinearEquiv.{u, v} J x)
      simpa using hx
    simp [hg]
  | succ n =>
    have : HasProjectiveDimensionLE (F.obj (ModuleCat.of (A ⧸ J) (Shrink.{v} (A ⧸ J)))) 1 :=
      hasProjectiveDimensionLE_one_restrictScalars_regular J
    exact HasProjectiveDimensionLT.subsingleton _ 2 (n + 2) (by omega) (F.obj Y)

/-- For a projective idempotent two-sided ideal `J`, every projective `(A ⧸ J)`-module has
vanishing positive `Ext` over `A` into every `(A ⧸ J)`-module. -/
theorem subsingleton_ext_restrictScalars_of_projective [Small.{v} A]
    (hJ : J.asIdeal * J.asIdeal = J.asIdeal) [HasExt.{w'} (ModuleCat.{v} A)]
    (P Y : ModuleCat.{v} (A ⧸ J)) [Projective P] (n : ℕ) :
    Subsingleton (Ext.{w'}
      ((ModuleCat.restrictScalars.{v} (Quotient.mkRingHom J)).obj P)
      ((ModuleCat.restrictScalars.{v} (Quotient.mkRingHom J)).obj Y) (n + 1)) := by
  have : Small.{v} (A ⧸ J) := small_of_surjective (Quotient.mk_surjective J)
  let F := ModuleCat.restrictScalars.{v} (Quotient.mkRingHom J)
  obtain ⟨c, ⟨hc⟩, ⟨ret⟩⟩ := ModuleCat.exists_retract_coproduct_shrink P
  have := subsingleton_ext_restrictScalars_regular J hJ Y n
  have hcop : Subsingleton (Ext.{w'} (F.obj c.pt) (F.obj Y) (n + 1)) :=
    (Ext.coproductAddEquiv (isColimitCofanMkObjOfIsColimit F _ c.inj hc)
      (F.obj Y) (n + 1)).subsingleton_congr.mpr inferInstance
  exact (ret.map F).subsingleton_ext (F.obj Y) (n + 1)

/-- **Dlab–Ringel Appendix, Statement 3.** If `J` is an idempotent two-sided ideal that is
projective as a left `A`-module, then restriction of scalars along `A →+* A ⧸ J` induces a
bijection `Ext_{A ⧸ J}^n(X, Y) → Ext_A^n(X, Y)` for all `(A ⧸ J)`-modules `X, Y` and all `n`. -/
theorem bijective_mapExtAddHom_restrictScalars [Small.{v} A]
    (hJ : J.asIdeal * J.asIdeal = J.asIdeal)
    [HasExt.{w} (ModuleCat.{v} (A ⧸ J))] [HasExt.{w'} (ModuleCat.{v} A)]
    (X Y : ModuleCat.{v} (A ⧸ J)) (n : ℕ) :
    Function.Bijective
      ((ModuleCat.restrictScalars.{v} (Quotient.mkRingHom J)).mapExtAddHom.{w, w'} X Y n) := by
  have : Small.{v} (A ⧸ J) := small_of_surjective (Quotient.mk_surjective J)
  let F := ModuleCat.restrictScalars.{v} (Quotient.mkRingHom J)
  have hsurj : Function.Surjective (Quotient.mkRingHom J) := by
    rw [Quotient.coe_mkRingHom]
    exact Quotient.mk_surjective J
  have : F.Full := (Quotient.mkRingHom J).full_restrictScalars hsurj
  induction n using Nat.twoStepInduction generalizing X with
  | zero =>
    exact Ext.mapExactFunctor_bijective_zero F X Y
  | one =>
    have hS := X.shortExact_projectiveShortComplex
    have := subsingleton_ext_restrictScalars_of_projective J hJ X.projectiveShortComplex.X₂ Y 0
    refine ⟨F.mapExt_one_injective_of_map_surjective X Y (fun _ ↦ F.map_surjective) F.map_injective,
      F.mapExt_one_surjective_of_shortExact hS Y F.map_surjective
        (F.mapExt_one_injective_of_map_surjective _ _ (fun _ ↦ F.map_surjective) F.map_injective)
        (fun e ↦ ⟨0, Subsingleton.elim _ _⟩)⟩
  | more n _ ih =>
    have hS := X.shortExact_projectiveShortComplex
    have hB : Function.Bijective (hS.extClass.precomp Y (add_comm 1 (n + 1))) :=
      hS.extClass_precomp_bijective_of_projective Y (add_comm 1 (n + 1))
    have hA : Function.Bijective
        ((hS.map_of_exact F).extClass.precomp (F.obj Y) (add_comm 1 (n + 1))) :=
      (hS.map_of_exact F).extClass_precomp_bijective (F.obj Y) (add_comm 1 (n + 1))
        (subsingleton_ext_restrictScalars_of_projective J hJ X.projectiveShortComplex.X₂ Y n)
        (subsingleton_ext_restrictScalars_of_projective J hJ X.projectiveShortComplex.X₂ Y (n + 1))
    have hsq : F.mapExtAddHom.{w, w'} X Y (n + 2) ∘ hS.extClass.precomp Y (add_comm 1 (n + 1)) =
        (hS.map_of_exact F).extClass.precomp (F.obj Y) (add_comm 1 (n + 1)) ∘
          F.mapExtAddHom.{w, w'} X.projectiveShortComplex.X₁ Y (n + 1) := by
      ext e
      simp only [Function.comp_apply, Functor.mapExtAddHom_apply, Ext.precomp,
        Ext.bilinearComp_apply_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
    exact (Function.Bijective.of_comp_iff _ hB).1 (hsq ▸ hA.comp (ih X.projectiveShortComplex.X₁))

/-- The additive isomorphism `Ext_{A ⧸ J}^n(X, Y) ≃+ Ext_A^n(X, Y)` induced by restriction of
scalars along the quotient by a projective idempotent two-sided ideal `J`. -/
noncomputable def extRestrictScalarsAddEquiv [Small.{v} A]
    (hJ : J.asIdeal * J.asIdeal = J.asIdeal)
    [HasExt.{w} (ModuleCat.{v} (A ⧸ J))] [HasExt.{w'} (ModuleCat.{v} A)]
    (X Y : ModuleCat.{v} (A ⧸ J)) (n : ℕ) :
    Ext.{w} X Y n ≃+
      Ext.{w'}
        ((ModuleCat.restrictScalars.{v} (Quotient.mkRingHom J)).obj X)
        ((ModuleCat.restrictScalars.{v} (Quotient.mkRingHom J)).obj Y) n :=
  AddEquiv.ofBijective _ (bijective_mapExtAddHom_restrictScalars J hJ X Y n)

@[simp]
theorem extRestrictScalarsAddEquiv_apply [Small.{v} A]
    (hJ : J.asIdeal * J.asIdeal = J.asIdeal)
    [HasExt.{w} (ModuleCat.{v} (A ⧸ J))] [HasExt.{w'} (ModuleCat.{v} A)]
    (X Y : ModuleCat.{v} (A ⧸ J)) (n : ℕ) (e : Ext.{w} X Y n) :
    extRestrictScalarsAddEquiv J hJ X Y n e =
      e.mapExactFunctor (ModuleCat.restrictScalars.{v} (Quotient.mkRingHom J)) :=
  (rfl)

/-! ### Statement 4: Descent of projective dimension and global dimension to the quotient -/

/-- For a projective idempotent two-sided ideal `J`, a projective-dimension bound over `A`
descends to `(A ⧸ J)`. -/
theorem hasProjectiveDimensionLT_of_restrictScalars [Small.{v} A]
    (hJ : J.asIdeal * J.asIdeal = J.asIdeal)
    (X : ModuleCat.{v} (A ⧸ J)) (n : ℕ)
    [HasProjectiveDimensionLT ((ModuleCat.restrictScalars.{v} (Quotient.mkRingHom J)).obj X) n] :
    HasProjectiveDimensionLT X n := by
  let := HasExt.standard (ModuleCat.{v} (A ⧸ J))
  let := HasExt.standard (ModuleCat.{v} A)
  rw [hasProjectiveDimensionLT_iff]
  intro i hi Y e
  apply (bijective_mapExtAddHom_restrictScalars J hJ X Y i).1
  rw [map_zero]
  exact Ext.eq_zero_of_hasProjectiveDimensionLT _ n hi

/-- For a projective idempotent two-sided ideal `J`, every `(A ⧸ J)`-module `X` satisfies
`pd_{A ⧸ J} X ≤ pd_A X`. -/
theorem projectiveDimension_le_restrictScalars [Small.{v} A]
    (hJ : J.asIdeal * J.asIdeal = J.asIdeal) (X : ModuleCat.{v} (A ⧸ J)) :
    projectiveDimension X ≤
      projectiveDimension ((ModuleCat.restrictScalars.{v} (Quotient.mkRingHom J)).obj X) :=
  projectiveDimension_le_projectiveDimension_iff.2 fun n _ ↦
    hasProjectiveDimensionLT_of_restrictScalars J hJ X n

/-- **Dlab–Ringel Appendix, Statement 4.** Passing to the quotient by a projective idempotent
two-sided ideal does not increase the left global dimension: `gldim (A ⧸ J) ≤ gldim A`. -/
theorem globalDimension_quotient_le [Small.{v} A] (hJ : J.asIdeal * J.asIdeal = J.asIdeal) :
    globalDimension.{v} (A ⧸ J) ≤ globalDimension.{v} A :=
  (Abelian.globalDimension_le_iff (ModuleCat.{v} (A ⧸ J)) _).mpr fun X ↦
    (projectiveDimension_le_restrictScalars J hJ X).trans
      (Abelian.projectiveDimension_le_globalDimension _)

end IdempotentProjective

end TwoSidedIdeal
