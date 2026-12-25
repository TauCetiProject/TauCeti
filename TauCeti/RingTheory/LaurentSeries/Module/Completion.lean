/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
import TauCeti.Algebra.Category.ModuleCat.Tower.Filtration
public import TauCeti.RingTheory.LaurentSeries.Module.Rescale
public import TauCeti.RingTheory.LaurentSeries.CompleteFiltration
public import Mathlib.RingTheory.AdicCompletion.Basic
import TauCeti.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.RingTheory.LaurentSeries.Module.Exact

/-!
# Completing and localizing Laurent series lattices

For any coefficient module, each power series lattice is complete for the ideal generated
by the parameter. Inverting the parameter then recovers the full Laurent series module.
After an arbitrary change of coefficient rings, the new lattice identifies with the inverse
limit of the finite windows extended separately. This comparison intertwines multiplication
by the parameter with the finite shifts. It is natural in the module and compatible
with successive coefficient extensions. Right exact sequences and splittings are
preserved on the resulting limits.
-/

public section

open LinearMap

open scoped PowerSeries LaurentSeries Pointwise TensorProduct
open HahnModule

namespace TauCeti.HahnModule

section

variable (R V : Type*) [Ring R] [AddCommGroup V] [Module R V]

private noncomputable def jetSteps (a : ℤ) (n : ℕ) : Submodule R (lattice R V a) :=
  (lattice R V (a + n)).comap (lattice R V a).subtype

private theorem complete_jetSteps (a : ℤ) : IsCompleteFiltration (jetSteps R V a) := by
  let ι := (ofLinearEquiv R (Γ := ℤ) (V := V)).symm.toLinearMap ∘ₗ (lattice R V a).subtype
  have hc := (LaurentSeries.isCompleteFiltration_lattice R V a).comap ι
    ((ofLinearEquiv R).symm.injective.comp (lattice R V a).subtype_injective) (by
      intro y hy
      simp only [Nat.cast_zero, add_zero] at hy
      refine ⟨⟨of R y, (of_mem_lattice_iff R V).mpr hy⟩, ?_⟩
      simp [ι])
  convert hc using 1
  funext n
  ext x
  simp [jetSteps, Submodule.mem_comap, mem_lattice_iff, LaurentSeries.mem_lattice_iff, ι]

end

variable (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]

/-- The adic steps inside a lattice are precisely the higher lattices. -/
theorem pow_smul_top_powerSeriesLattice (a : ℤ) (n : ℕ) :
    (Ideal.span {PowerSeries.X} : Ideal R⟦X⟧) ^ n •
      (⊤ : Submodule R⟦X⟧ (powerSeriesLattice R V a)) =
    (powerSeriesLattice R V (a + n)).comap (powerSeriesLattice R V a).subtype := by
  apply Submodule.map_injective_of_injective (powerSeriesLattice R V a).subtype_injective
  rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype,
    Submodule.map_comap_eq_of_le (by
      rw [Submodule.range_subtype]
      exact powerSeriesLattice_antitone R V (by omega)),
    Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    X_pow_smul_powerSeriesLattice]

/-- The parameter-adic filtration is complete, even for infinitely generated coefficients. -/
instance isAdicComplete_powerSeriesLattice (a : ℤ) :
    IsAdicComplete (Ideal.span {PowerSeries.X} : Ideal R⟦X⟧) (powerSeriesLattice R V a) := by
  let L := powerSeriesLattice R V a
  let ι := (L.subtype.restrictScalars R).codRestrict (lattice R V a)
    (fun x ↦ (mem_powerSeriesLattice R V).mp x.property)
  have hc := (complete_jetSteps R V a).comap ι
    (fun _ _ h ↦ Subtype.ext (congrArg (fun z : lattice R V a ↦ z.val) h)) (by
      intro y _
      exact ⟨⟨y.val, (mem_powerSeriesLattice R V).mpr y.property⟩, rfl⟩)
  have he (n : ℕ) (x : L) : ι x ∈ jetSteps R V a n ↔
      x ∈ (Ideal.span {PowerSeries.X} : Ideal R⟦X⟧) ^ n • (⊤ : Submodule R⟦X⟧ L) := by
    rw [pow_smul_top_powerSeriesLattice, Submodule.mem_comap, mem_powerSeriesLattice]
    -- The codomain restriction in ι leaves the underlying series unchanged.
    rfl
  rw [isAdicComplete_iff]
  constructor
  · constructor
    intro x hx
    apply hc.eq_zero_of_forall_mem
    intro n
    exact (he n x).mpr (SModEq.zero.mp (hx n))
  · constructor
    intro x hx
    obtain ⟨y, hy⟩ := hc.exists_limit x fun n ↦
      (he n _).mpr (SModEq.sub_mem.mp (hx (Nat.le_succ n)).symm)
    exact ⟨y, fun n ↦ (SModEq.sub_mem.mpr ((he n _).mp (hy n))).symm⟩


/-- The inclusion of any lattice exhibits the Laurent series module as its localization. -/
instance isLocalizedModule_powerSeriesLattice (a : ℤ) :
    IsLocalizedModule (Submonoid.powers (PowerSeries.X : R⟦X⟧))
      (powerSeriesLattice R V a).subtype := by
  apply Submodule.isLocalizedModule_subtype_of_span_eq_top (F := R⸨X⸩)
  apply top_unique
  intro y _
  obtain ⟨n, hn⟩ := exists_X_pow_smul_mem_powerSeriesLattice R V a (fun _ : Unit ↦ y)
  let t : Submonoid.powers (PowerSeries.X : R⟦X⟧) := ⟨_, n, rfl⟩
  have ht := IsLocalization.map_units R⸨X⸩ t
  rw [← Submodule.smul_mem_iff_of_isUnit _ ht, IsScalarTower.algebraMap_smul]
  exact Submodule.subset_span (hn ())

/-- Localizing the adic completion of any lattice gives all module-valued Laurent series. -/
noncomputable def localizedCompletionEquiv (a : ℤ) :
    R⸨X⸩ ⊗[R⟦X⟧] AdicCompletion (Ideal.span {PowerSeries.X} : Ideal R⟦X⟧)
      (powerSeriesLattice R V a) ≃ₗ[R⸨X⸩] HahnModule ℤ R V :=
  (IsLocalizedModule.isBaseChange (Submonoid.powers (PowerSeries.X : R⟦X⟧)) R⸨X⸩
    ((powerSeriesLattice R V a).subtype ∘ₗ
      (AdicCompletion.ofLinearEquiv (Ideal.span {PowerSeries.X} : Ideal R⟦X⟧)
        (powerSeriesLattice R V a)).symm.toLinearMap)).equiv

/-- Localizing a completed element evaluates it in the complete lattice before scaling. -/
@[simp]
theorem localizedCompletionEquiv_tmul (a : ℤ) (p : R⸨X⸩)
    (y : AdicCompletion (Ideal.span {PowerSeries.X} : Ideal R⟦X⟧) (powerSeriesLattice R V a)) :
    localizedCompletionEquiv R V a (p ⊗ₜ[R⟦X⟧] y) =
      p • ((AdicCompletion.ofLinearEquiv _ _).symm y).val := by
  rw [localizedCompletionEquiv, IsBaseChange.equiv_tmul, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, Submodule.subtype_apply]

/-- On a lattice element the comparison is Laurent scalar multiplication. -/
theorem localizedCompletionEquiv_tmul_of (a : ℤ) (p : R⸨X⸩) (x : powerSeriesLattice R V a) :
    localizedCompletionEquiv R V a (p ⊗ₜ[R⟦X⟧] AdicCompletion.of _ _ x) = p • x.val := by
  rw [localizedCompletionEquiv_tmul, AdicCompletion.ofLinearEquiv_symm_of]

/-- The inverse comparison sends elements of the lattice to fractions with denominator one. -/
@[simp]
theorem localizedCompletionEquiv_symm_coe (a : ℤ) (x : powerSeriesLattice R V a) :
    (localizedCompletionEquiv R V a).symm x.val =
      1 ⊗ₜ[R⟦X⟧] AdicCompletion.of _ _ x := by
  rw [LinearEquiv.symm_apply_eq, localizedCompletionEquiv_tmul_of, one_smul]

/-- Equality of finite jets is congruence modulo the corresponding power of `X`. -/
theorem latticeJet_eq_iff_sModEq (a : ℤ) (n : ℕ) (x y : powerSeriesLattice R V a) :
    latticeJet R V a n x = latticeJet R V a n y ↔
      x ≡ y [SMOD ((Ideal.span {PowerSeries.X} : Ideal R⟦X⟧) ^ n • ⊤ :
        Submodule R⟦X⟧ (powerSeriesLattice R V a))] := by
  rw [latticeJet_eq_iff_sub_mem, SModEq.sub_mem, pow_smul_top_powerSeriesLattice,
    Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub]

section Jets

variable (R V : Type*) [Ring R] [AddCommGroup V] [Module R V]

open ModuleTower

private noncomputable def jetComponent (a : ℤ) (n : ℕ) :
    (quotients _ (complete_jetSteps R V a).antitone).obj (Opposite.op n) ≃ₗ[R]
      latticeQuotient R V a (a + n) :=
  quotientsObjEquiv _ (complete_jetSteps R V a).antitone n

private theorem jetComponent_mk (a : ℤ) (n : ℕ) (x : lattice R V a) :
    jetComponent R V a n (quotientsπ _ (complete_jetSteps R V a).antitone n x) =
      Submodule.Quotient.mk x :=
  quotientsObjEquiv_quotientsπ _ _ _ _

private theorem jetComponent_transition (a : ℤ) {i j : ℕ} (h : j ≤ i)
    (x : (quotients _ (complete_jetSteps R V a).antitone).obj (Opposite.op i)) :
    jetComponent R V a j ((quotients _ (complete_jetSteps R V a).antitone).transitionOfLE h x) =
      latticeQuotientProjection R V a (by omega : a + (j : ℤ) ≤ a + i)
        (jetComponent R V a i x) := by
  obtain ⟨y, rfl⟩ := quotientsπ_surjective _ (complete_jetSteps R V a).antitone i x
  rw [transitionOfLE_quotientsπ, jetComponent_mk, jetComponent_mk, latticeQuotientProjection_mk]

/-- A compatible family of finite windows determines a unique lattice element. -/
theorem existsUnique_latticeJet (a : ℤ) (q : ∀ n : ℕ, latticeQuotient R V a (a + n))
    (hq : ∀ m n : ℕ, ∀ h : m ≤ n, latticeQuotientProjection R V a
      (show a + (m : ℤ) ≤ a + n by omega) (q n) = q m) :
    ∃! x : powerSeriesLattice R V a, ∀ n, latticeJet R V a n x = q n := by
  let J := jetSteps R V a
  have hc := complete_jetSteps R V a
  let y : (quotients J hc.antitone).lim :=
    ⟨fun n ↦ (jetComponent R V a n).symm (q n), ModuleTower.mem_lim _ |>.mpr fun n ↦ by
      apply (jetComponent R V a n).injective
      rw [← transitionOfLE_succ, jetComponent_transition, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
      exact hq n (n + 1) (Nat.le_succ n)⟩
  have hy (n) : jetComponent R V a n (y.val n) = q n := LinearEquiv.apply_symm_apply _ _
  have he (x : lattice R V a) :
      toLimQuotients J hc.antitone x = y ↔
        ∀ n, latticeJet R V a n ⟨x.val, (mem_powerSeriesLattice R V).mpr x.property⟩ = q n := by
    rw [Subtype.ext_iff, funext_iff]
    refine forall_congr' fun n ↦ ?_
    rw [coe_toLimQuotients_apply, ← (jetComponent R V a n).injective.eq_iff, jetComponent_mk]
    rw [latticeJet_apply, hy]
  obtain ⟨x, hx⟩ := hc.toLimQuotients_bijective.surjective y
  refine ⟨⟨x.val, (mem_powerSeriesLattice R V).mpr x.property⟩, (he x).mp hx, fun z hz ↦ ?_⟩
  let w : lattice R V a := ⟨z.val, (mem_powerSeriesLattice R V).mp z.property⟩
  exact Subtype.ext (congrArg (fun u : lattice R V a ↦ u.val)
    (hc.toLimQuotients_bijective.injective (((he w).mpr hz).trans hx.symm)))

end Jets

/-- Every compatible family of scalar-extended windows consists of the jets of a unique
element in the lattice over the new ring. No flatness is required. -/
theorem existsUnique_baseChange_latticeJet (A : Type*) [Ring A] [Algebra R A] (a : ℤ)
    (q : ∀ n : ℕ, A ⊗[R] latticeQuotient R V a (a + n))
    (hq : ∀ m n : ℕ, ∀ h : m ≤ n, (latticeQuotientProjection R V a
      (show a + (m : ℤ) ≤ a + n by omega)).baseChange A (q n) = q m) :
    ∃! x : powerSeriesLattice A (A ⊗[R] V) a, ∀ n,
      latticeJet A (A ⊗[R] V) a n x = latticeQuotientBaseChange R V A a (a + n) (q n) := by
  apply existsUnique_latticeJet
  intro m n h
  rw [← latticeQuotientBaseChange_projection, hq m n h]

open CategoryTheory Opposite

variable (A : Type*) [Ring A] [Algebra R A]

/-- The tower obtained by extending scalars separately on every finite coefficient window. -/
@[expose] noncomputable def baseChangeJetTower (a : ℤ) : ModuleTower A where
  obj n := ModuleCat.of A (A ⊗[R] latticeQuotient R V a (a + (n.unop : ℤ)))
  map {m n} f := ModuleCat.ofHom ((latticeQuotientProjection R V a
    (show a + (n.unop : ℤ) ≤ a + (m.unop : ℤ) by have := leOfHom f.unop; omega)).baseChange A)
  map_id n := by
    rw [latticeQuotientProjection_refl, LinearMap.baseChange_id]
    exact ModuleCat.ofHom_id
  map_comp f g := by
    apply ModuleCat.hom_ext
    simp only [ModuleCat.hom_ofHom, ModuleCat.hom_comp, ← LinearMap.baseChange_comp,
      latticeQuotientProjection_comp]

@[simp]
theorem baseChangeJetTower_transitionOfLE (a : ℤ) {m n : ℕ} (h : m ≤ n) :
    (baseChangeJetTower R V A a).transitionOfLE h =
      (latticeQuotientProjection R V a (show a + (m : ℤ) ≤ a + n by omega)).baseChange A := by
  rw [ModuleTower.transitionOfLE_def]
  exact ModuleCat.hom_ofHom _

@[simp]
theorem baseChangeJetTower_transition (a : ℤ) (n : ℕ) :
    (baseChangeJetTower R V A a).transition n =
      (latticeQuotientProjection R V a
        (show a + (n : ℤ) ≤ a + ((n + 1 : ℕ) : ℤ) by omega)).baseChange A := by
  rw [ModuleTower.transition_def]
  exact ModuleCat.hom_ofHom _

/-- The component of a compatible family in the tensor product of the finite window. -/
noncomputable def jetLimitπ (a : ℤ) (n : ℕ) :
    (baseChangeJetTower R V A a).lim →ₗ[A] A ⊗[R] latticeQuotient R V a (a + n) :=
  (baseChangeJetTower R V A a).limπ n

theorem jetLimitπ_eq_limπ (a : ℤ) (n : ℕ) :
    jetLimitπ R V A a n = (baseChangeJetTower R V A a).limπ n := (rfl)

/-- Two families agree if all their finite tensor components agree. -/
@[ext]
theorem jetLimit_ext {a : ℤ} {x y : (baseChangeJetTower R V A a).lim}
    (h : ∀ n, jetLimitπ R V A a n x = jetLimitπ R V A a n y) : x = y := by
  apply ModuleTower.lim_ext
  intro n
  rw [← jetLimitπ_eq_limπ]
  exact h n

theorem jetLimitπ_apply (a : ℤ) (n : ℕ) (x : (baseChangeJetTower R V A a).lim) :
    jetLimitπ R V A a n x = x.val n :=
  (baseChangeJetTower R V A a).limπ_apply n x

/-- Truncating a tensor component of a compatible family gives the shorter component. -/
@[simp]
theorem projection_baseChange_jetLimitπ (a : ℤ) {m n : ℕ} (hmn : m ≤ n)
    (x : (baseChangeJetTower R V A a).lim) :
    (latticeQuotientProjection R V a (show a + (m : ℤ) ≤ a + n by omega)).baseChange A
      (jetLimitπ R V A a n x) = jetLimitπ R V A a m x := by
  have h := LinearMap.congr_fun ((baseChangeJetTower R V A a).transitionOfLE_comp_limπ hmn) x
  rw [LinearMap.comp_apply, baseChangeJetTower_transitionOfLE] at h
  rw [jetLimitπ_eq_limπ, jetLimitπ_eq_limπ]
  exact h

/-- A lift into the limit has the prescribed tensor components. -/
@[simp]
theorem jetLimitπ_limLift (a : ℤ) {P : Type*} [AddCommGroup P] [Module A P]
    (f : ∀ n : ℕ, P →ₗ[A] (baseChangeJetTower R V A a).obj (op n))
    (hf : ∀ n, (baseChangeJetTower R V A a).transition n ∘ₗ f (n + 1) = f n)
    (x : P) (n : ℕ) :
    jetLimitπ R V A a n ((baseChangeJetTower R V A a).limLift f hf x) = f n x :=
  (jetLimitπ_apply R V A a n _).trans ((baseChangeJetTower R V A a).coe_limLift_apply f hf x n)

/-- Assemble a compatible family of maps into the finite tensor products. -/
noncomputable def jetLimitLift (a : ℤ) {P : Type*} [AddCommGroup P] [Module A P]
    (f : ∀ n : ℕ, P →ₗ[A] A ⊗[R] latticeQuotient R V a (a + n))
    (hf : ∀ n, (baseChangeJetTower R V A a).transition n ∘ₗ f (n + 1) = f n) :
    P →ₗ[A] (baseChangeJetTower R V A a).lim :=
  (baseChangeJetTower R V A a).limLift f hf

/-- A lift into the limit has the prescribed tensor components. -/
@[simp]
theorem jetLimitπ_jetLimitLift (a : ℤ) {P : Type*} [AddCommGroup P] [Module A P]
    (f : ∀ n : ℕ, P →ₗ[A] A ⊗[R] latticeQuotient R V a (a + n))
    (hf : ∀ n, (baseChangeJetTower R V A a).transition n ∘ₗ f (n + 1) = f n)
    (x : P) (n : ℕ) :
    jetLimitπ R V A a n (jetLimitLift R V A a f hf x) = f n x :=
  jetLimitπ_limLift R V A a f hf x n

private theorem projection_baseChange_jet (a : ℤ) (n : ℕ)
    (x : powerSeriesLattice A (A ⊗[R] V) a) :
    (latticeQuotientProjection R V a
      (show a + (n : ℤ) ≤ a + ↑(n + 1 : ℕ) by omega)).baseChange A
        ((latticeQuotientBaseChange R V A a (a + ↑(n + 1 : ℕ))).symm
          (latticeJet A (A ⊗[R] V) a (n + 1) x)) =
      (latticeQuotientBaseChange R V A a (a + n)).symm (latticeJet A (A ⊗[R] V) a n x) := by
  apply (latticeQuotientBaseChange R V A a (a + n)).injective
  rw [latticeQuotientBaseChange_projection, LinearEquiv.apply_symm_apply,
    latticeQuotientProjection_latticeJet, LinearEquiv.apply_symm_apply]

/-- Truncating a series over the new coefficients gives a compatible family of tensors. -/
noncomputable def toBaseChangeJetLimit (a : ℤ) :
    powerSeriesLattice A (A ⊗[R] V) a →ₗ[A] (baseChangeJetTower R V A a).lim :=
  jetLimitLift R V A a (fun n ↦
    (latticeQuotientBaseChange R V A a (a + n)).symm.toLinearMap ∘ₗ
      (latticeJet A (A ⊗[R] V) a n).restrictScalars A) (by
        intro n
        apply LinearMap.ext
        intro x
        rw [baseChangeJetTower_transition]
        -- The tower object is the tensor product bundled as an A-module.
        exact projection_baseChange_jet R V A a n x)

/-- The finite base change comparison sends the `n`-th component of
`toBaseChangeJetLimit x` to the `n`-th jet of `x`. -/
@[simp]
theorem latticeQuotientBaseChange_jetLimitπ_toBaseChangeJetLimit (a : ℤ)
    (x : powerSeriesLattice A (A ⊗[R] V) a) (n : ℕ) :
    latticeQuotientBaseChange R V A a (a + n)
      (jetLimitπ R V A a n (toBaseChangeJetLimit R V A a x)) =
      latticeJet A (A ⊗[R] V) a n x := by
  rw [toBaseChangeJetLimit, jetLimitπ_jetLimitLift]
  rw [LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, LinearMap.restrictScalars_apply]

theorem jetLimitπ_toBaseChangeJetLimit_eq_iff (a : ℤ) (x : powerSeriesLattice A (A ⊗[R] V) a)
    (n : ℕ) (y : A ⊗[R] latticeQuotient R V a (a + n)) :
    jetLimitπ R V A a n (toBaseChangeJetLimit R V A a x) = y ↔
      latticeJet A (A ⊗[R] V) a n x = latticeQuotientBaseChange R V A a (a + n) y := by
  rw [← latticeQuotientBaseChange_jetLimitπ_toBaseChangeJetLimit]
  exact (latticeQuotientBaseChange R V A a (a + n)).injective.eq_iff.symm

open ModuleTower

private theorem jetComponentIso_apply (a : ℤ) (n : ℕ)
    (x : A ⊗[R] latticeQuotient R V a (a + n)) :
    (((latticeQuotientBaseChange R V A a (a + n)).trans
      (jetComponent A (A ⊗[R] V) a n).symm).toModuleIso.hom).hom x =
    (jetComponent A (A ⊗[R] V) a n).symm
      (latticeQuotientBaseChange R V A a (a + n) x) := rfl

private noncomputable def jetTowerIso (a : ℤ) :
    baseChangeJetTower R V A a ≅
      quotients _ (complete_jetSteps A (A ⊗[R] V) a).antitone :=
  NatIso.ofComponents (fun n ↦ ((latticeQuotientBaseChange R V A a (a + n.unop)).trans
    (jetComponent A (A ⊗[R] V) a n.unop).symm).toModuleIso)
    (by
      rintro ⟨i⟩ ⟨j⟩ f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply (jetComponent A (A ⊗[R] V) a j).injective
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, map_hom_eq_transitionOfLE,
        baseChangeJetTower_transitionOfLE]
      rw [jetComponent_transition]
      refine (congrArg (jetComponent A (A ⊗[R] V) a j)
        (jetComponentIso_apply R V A a j
          ((latticeQuotientProjection R V a (show a + (j : ℤ) ≤ a + i by
            have : j ≤ i := leOfHom f.unop; omega)).baseChange A x))).trans ?_
      rw [LinearEquiv.apply_symm_apply]
      have h : a + (j : ℤ) ≤ a + i := by have : j ≤ i := leOfHom f.unop; omega
      refine (latticeQuotientBaseChange_projection R V A h x).trans ?_
      exact congrArg (latticeQuotientProjection A (A ⊗[R] V) a h)
        ((jetComponent A (A ⊗[R] V) a i).apply_symm_apply
          (latticeQuotientBaseChange R V A a (a + i) x)).symm)

private theorem jetTowerIso_hom_app_apply (a : ℤ) (n : ℕ)
    (x : (baseChangeJetTower R V A a).obj (op n)) :
    (((jetTowerIso R V A a).hom.app (op n)).hom x) =
    (jetComponent A (A ⊗[R] V) a n).symm
      (latticeQuotientBaseChange R V A a (a + n) x) :=
  jetComponentIso_apply R V A a n x

private theorem jetTowerIso_apply (a : ℤ) (x : powerSeriesLattice A (A ⊗[R] V) a) :
    limEquivOfIso (jetTowerIso R V A a) (toBaseChangeJetLimit R V A a x) =
      toLimQuotients _ (complete_jetSteps A (A ⊗[R] V) a).antitone
        ⟨x.val, (mem_powerSeriesLattice A _).mp x.property⟩ := by
  apply lim_ext
  intro n
  rw [limEquivOfIso_apply, ← LinearMap.comp_apply, limπ_comp_limMap, LinearMap.comp_apply]
  conv_rhs => rw [← LinearMap.comp_apply, limπ_comp_toLimQuotients]
  apply (jetComponent A (A ⊗[R] V) a n).injective
  rw [jetComponent_mk]
  rw [jetTowerIso_hom_app_apply, ← jetLimitπ_eq_limπ]
  rw [LinearEquiv.apply_symm_apply]
  exact (latticeQuotientBaseChange_jetLimitπ_toBaseChangeJetLimit R V A a x n).trans
    (latticeJet_apply A _ a n x)

/-- Finite base change followed by the inverse limit recovers the lattice over the new ring. -/
theorem toBaseChangeJetLimit_bijective (a : ℤ) :
    Function.Bijective (toBaseChangeJetLimit R V A a) := by
  let e : powerSeriesLattice A (A ⊗[R] V) a ≃ lattice A (A ⊗[R] V) a :=
    Equiv.subtypeEquivRight fun _ ↦ mem_powerSeriesLattice A _
  rw [← Function.Bijective.of_comp_iff' (limEquivOfIso (jetTowerIso R V A a)).bijective]
  have he : ⇑(limEquivOfIso (jetTowerIso R V A a)) ∘ ⇑(toBaseChangeJetLimit R V A a) =
      ⇑(toLimQuotients _ (complete_jetSteps A (A ⊗[R] V) a).antitone) ∘ ⇑e :=
    funext (jetTowerIso_apply R V A a)
  rw [he]
  exact (complete_jetSteps A (A ⊗[R] V) a).toLimQuotients_bijective.comp e.bijective

/-- Linear comparison of the new lattice with the limit of the extended finite jets. -/
noncomputable def baseChangeJetLimitEquiv (a : ℤ) :
    powerSeriesLattice A (A ⊗[R] V) a ≃ₗ[A] (baseChangeJetTower R V A a).lim :=
  LinearEquiv.ofBijective _ (toBaseChangeJetLimit_bijective R V A a)

@[simp]
theorem baseChangeJetLimitEquiv_apply (a : ℤ) (x : powerSeriesLattice A (A ⊗[R] V) a) :
    baseChangeJetLimitEquiv R V A a x = toBaseChangeJetLimit R V A a x := (rfl)

/-- Recover the finite windows of the series reconstructed from a compatible family. -/
@[simp]
theorem latticeJet_baseChangeJetLimitEquiv_symm (a : ℤ)
    (q : (baseChangeJetTower R V A a).lim) (n : ℕ) :
    latticeJet A (A ⊗[R] V) a n ((baseChangeJetLimitEquiv R V A a).symm q) =
      latticeQuotientBaseChange R V A a (a + n) (jetLimitπ R V A a n q) := by
  rw [← latticeQuotientBaseChange_jetLimitπ_toBaseChangeJetLimit, ← baseChangeJetLimitEquiv_apply,
    LinearEquiv.apply_symm_apply]

/-- Every tensor in a single finite window extends to a compatible family, even after
a nonflat change of coefficients. -/
theorem jetLimitπ_surjective (a : ℤ) (n : ℕ) : Function.Surjective (jetLimitπ R V A a n) := by
  intro y
  obtain ⟨x, hx⟩ := latticeJet_surjective A (A ⊗[R] V) a n
    (latticeQuotientBaseChange R V A a (a + n) y)
  refine ⟨toBaseChangeJetLimit R V A a x, ?_⟩
  rwa [jetLimitπ_toBaseChangeJetLimit_eq_iff]

/-- Two families agree at level `n` exactly when the difference of their reconstructed
series lies in the lattice starting at `a + n`. This also works for noncommutative algebras. -/
theorem jetLimitπ_eq_iff (a : ℤ) (n : ℕ) (x y : (baseChangeJetTower R V A a).lim) :
    jetLimitπ R V A a n x = jetLimitπ R V A a n y ↔
      ((baseChangeJetLimitEquiv R V A a).symm x).val -
        ((baseChangeJetLimitEquiv R V A a).symm y).val ∈
          powerSeriesLattice A (A ⊗[R] V) (a + n) := by
  rw [← (latticeQuotientBaseChange R V A a (a + n)).injective.eq_iff,
    ← latticeJet_baseChangeJetLimitEquiv_symm, ← latticeJet_baseChangeJetLimitEquiv_symm,
    latticeJet_eq_iff_sub_mem]

/-- Multiplication by the parameter corresponds to the finite shifts after base change. -/
theorem jetLimitπ_toBaseChangeJetLimit_X_smul (a : ℤ)
    (x : powerSeriesLattice A (A ⊗[R] V) a) (n : ℕ) :
    jetLimitπ R V A a n
      (toBaseChangeJetLimit R V A a ((PowerSeries.X : A⟦X⟧) • x)) =
    (latticeQuotientShift R V a (a + n)).baseChange A
      (jetLimitπ R V A a n (toBaseChangeJetLimit R V A a x)) := by
  rw [jetLimitπ_toBaseChangeJetLimit_eq_iff]
  refine Eq.trans ?_ (latticeQuotientBaseChange_shift R V A a (a + n) _).symm
  rw [latticeQuotientBaseChange_jetLimitπ_toBaseChangeJetLimit, map_smul,
    latticeQuotientShift_apply]

variable {R V A}

section Maps

variable (A) {W : Type*} [AddCommGroup W] [Module R W]

/-- The completed comparison is natural in the coefficient module at every level. -/
theorem jetLimitπ_toBaseChangeJetLimit_map (f : V →ₗ[R] W) (a : ℤ)
    (x : powerSeriesLattice A (A ⊗[R] V) a) (n : ℕ) :
    jetLimitπ R W A a n (toBaseChangeJetLimit R W A a
      (latticeMap (f.baseChange A) a x)) =
    (latticeQuotientMap f a (a + n)).baseChange A
      (jetLimitπ R V A a n (toBaseChangeJetLimit R V A a x)) := by
  rw [jetLimitπ_toBaseChangeJetLimit_eq_iff]
  refine Eq.trans ?_ (latticeQuotientBaseChange_map A f a (a + n) _).symm
  rw [latticeQuotientBaseChange_jetLimitπ_toBaseChangeJetLimit, latticeJet_map]

universe v

private theorem projection_baseChange_map (f : V →ₗ[R] W) (a : ℤ) {b c : ℤ} (h : b ≤ c) :
    (latticeQuotientProjection R W a h).baseChange A ∘ₗ
        (latticeQuotientMap f a c).baseChange A =
      (latticeQuotientMap f a b).baseChange A ∘ₗ
        (latticeQuotientProjection R V a h).baseChange A := by
  rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
  congr 1
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, latticeQuotientProjection_map]

/-- The morphism of towers given by extending the finite coefficient maps. -/
noncomputable def baseChangeJetTowerMap {V W : Type v}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] (f : V →ₗ[R] W) (a : ℤ) :
    baseChangeJetTower R V A a ⟶ baseChangeJetTower R W A a where
  app n := ModuleCat.ofHom ((latticeQuotientMap f a (a + (n.unop : ℤ))).baseChange A)
  naturality := by
    rintro ⟨m⟩ ⟨n⟩ h
    apply ModuleCat.hom_ext
    refine (ModuleCat.hom_comp ((baseChangeJetTower R V A a).map h) _).trans
      (Eq.trans ?_ (ModuleCat.hom_comp _ ((baseChangeJetTower R W A a).map h)).symm)
    rw [map_hom_eq_transitionOfLE,
      map_hom_eq_transitionOfLE, baseChangeJetTower_transitionOfLE,
      baseChangeJetTower_transitionOfLE]
    exact (projection_baseChange_map A f a
      (show a + (n : ℤ) ≤ a + m by have : n ≤ m := leOfHom h.unop; omega)).symm

/-- At each level the tower map is scalar extension of the finite window map. -/
@[simp]
theorem baseChangeJetTowerMap_app {V W : Type v}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] (f : V →ₗ[R] W)
    (a : ℤ) (n : ℕ) :
    ((baseChangeJetTowerMap A f a).app (op n)).hom =
      (latticeQuotientMap f a (a + n)).baseChange A := (rfl)

@[simp]
theorem baseChangeJetTowerMap_id (a : ℤ) :
    baseChangeJetTowerMap A (LinearMap.id : V →ₗ[R] V) a = 𝟙 _ := by
  apply NatTrans.ext
  funext n
  apply ModuleCat.hom_ext
  rw [baseChangeJetTowerMap_app, latticeQuotientMap_id, LinearMap.baseChange_id]
  rw [NatTrans.id_app, ModuleCat.hom_id]
  exact LinearMap.ext fun x ↦ LinearMap.id_apply x

theorem baseChangeJetTowerMap_comp {U V W : Type v}
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (g : W →ₗ[R] U) (f : V →ₗ[R] W) (a : ℤ) :
    baseChangeJetTowerMap A (g.comp f) a =
      baseChangeJetTowerMap A f a ≫ baseChangeJetTowerMap A g a := by
  apply NatTrans.ext
  funext n
  apply ModuleCat.hom_ext
  rw [NatTrans.comp_app, ModuleCat.hom_comp, baseChangeJetTowerMap_app,
    baseChangeJetTowerMap_app, baseChangeJetTowerMap_app, latticeQuotientMap_comp,
    LinearMap.baseChange_comp]
  exact LinearMap.ext fun x ↦ LinearMap.comp_apply _ _ x

/-- The inverse limit of the extended maps on finite jets. -/
noncomputable def baseChangeJetLimitMap (f : V →ₗ[R] W) (a : ℤ) :
    (baseChangeJetTower R V A a).lim →ₗ[A] (baseChangeJetTower R W A a).lim :=
  jetLimitLift R W A a (fun n ↦
    (latticeQuotientMap f a (a+n)).baseChange A ∘ₗ jetLimitπ R V A a n) (by
      intro n
      apply LinearMap.ext
      intro x
      have h := projection_baseChange_jetLimitπ R V A a (Nat.le_succ n) x
      rw [baseChangeJetTower_transition]
      refine (LinearMap.congr_fun (projection_baseChange_map A f a
        (show a + (n : ℤ) ≤ a + ↑(n + 1 : ℕ) by omega)) (jetLimitπ R V A a (n + 1) x)).trans ?_
      exact congrArg ((latticeQuotientMap f a (a + n)).baseChange A) h)

/-- On each projection this is exactly the scalar extension of the finite map. -/
@[simp]
theorem jetLimitπ_baseChangeJetLimitMap (f : V →ₗ[R] W) (a : ℤ)
    (x : (baseChangeJetTower R V A a).lim) (n : ℕ) :
    jetLimitπ R W A a n (baseChangeJetLimitMap A f a x) =
      (latticeQuotientMap f a (a + n)).baseChange A (jetLimitπ R V A a n x) := by
  rw [baseChangeJetLimitMap, jetLimitπ_jetLimitLift]
  rw [LinearMap.comp_apply]

/-- For coefficient modules in one universe this is the limit map of the tower morphism.
The componentwise definition also allows the two modules to live in different universes. -/
theorem baseChangeJetLimitMap_eq_limMap {V W : Type v}
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (f : V →ₗ[R] W) (a : ℤ) :
    baseChangeJetLimitMap A f a = ModuleTower.limMap (baseChangeJetTowerMap A f a) := by
  apply LinearMap.ext
  intro x
  apply jetLimit_ext R W A
  intro n
  rw [jetLimitπ_baseChangeJetLimitMap]
  have h := LinearMap.congr_fun (ModuleTower.limπ_comp_limMap (baseChangeJetTowerMap A f a) n) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, baseChangeJetTowerMap_app] at h
  rw [jetLimitπ_eq_limπ, jetLimitπ_eq_limπ]
  exact h.symm

/-- The comparison carries the extended lattice map to the induced map on limits. -/
theorem baseChangeJetLimitMap_comp_equiv (f : V →ₗ[R] W) (a : ℤ) :
    (baseChangeJetLimitMap A f a).comp (baseChangeJetLimitEquiv R V A a).toLinearMap =
      (baseChangeJetLimitEquiv R W A a).toLinearMap.comp
        ((latticeMap (f.baseChange A) a).restrictScalars A) := by
  apply LinearMap.ext
  intro x
  apply jetLimit_ext R _ A
  intro n
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, jetLimitπ_baseChangeJetLimitMap,
    baseChangeJetLimitEquiv_apply, LinearMap.restrictScalars_apply,
    jetLimitπ_toBaseChangeJetLimit_map]

/-- Iterating coefficient maps on the limit agrees with mapping their composite. -/
theorem baseChangeJetLimitMap_comp {U : Type*} [AddCommGroup U] [Module R U]
    (g : W →ₗ[R] U) (f : V →ₗ[R] W) (a : ℤ) :
    baseChangeJetLimitMap A (g.comp f) a =
      (baseChangeJetLimitMap A g a).comp (baseChangeJetLimitMap A f a) := by
  apply LinearMap.ext
  intro x
  apply jetLimit_ext R _ A
  intro n
  simp only [LinearMap.comp_apply, jetLimitπ_baseChangeJetLimitMap,
    latticeQuotientMap_comp, LinearMap.baseChange_comp]

@[simp]
theorem baseChangeJetLimitMap_id (a : ℤ) :
    baseChangeJetLimitMap A (LinearMap.id : V →ₗ[R] V) a = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply jetLimit_ext R _ A
  intro n
  simp only [jetLimitπ_baseChangeJetLimitMap, latticeQuotientMap_id, LinearMap.baseChange_id,
    LinearMap.id_apply]

end Maps

variable (R V) (A : Type*) [CommRing A] [Algebra R A]

open TensorProduct.AlgebraTensorModule

variable (B : Type*) [Ring B] [Algebra A B] [Algebra R B] [IsScalarTower R A B]

/-- Each component of the completed comparison respects a tower of coefficient rings. -/
theorem jetLimitπ_toBaseChangeJetLimit_trans (a : ℤ)
    (x : powerSeriesLattice B (B ⊗[A] (A ⊗[R] V)) a) (n : ℕ) :
    jetLimitπ R V B a n (toBaseChangeJetLimit R V B a
      (latticeMap (cancelBaseChange R A B B V).toLinearMap a x)) =
    cancelBaseChange R A B B (latticeQuotient R V a (a + n))
      (((latticeQuotientBaseChange R V A a (a + n)).baseChange A B _ _).symm
        (jetLimitπ A (A ⊗[R] V) B a n
          (toBaseChangeJetLimit A (A ⊗[R] V) B a x))) := by
  apply (latticeQuotientBaseChange R V B a (a + n)).injective
  rw [latticeQuotientBaseChange_jetLimitπ_toBaseChangeJetLimit,
    ← latticeQuotientBaseChange_trans R V A B, latticeJet_map]
  refine congrArg (latticeQuotientMap _ _ _)
    ((latticeQuotientBaseChange_jetLimitπ_toBaseChangeJetLimit A (A ⊗[R] V) B a x n).symm.trans ?_)
  exact congrArg (latticeQuotientBaseChange A (A ⊗[R] V) B a (a + n))
    (((latticeQuotientBaseChange R V A a (a + n)).baseChange A B _ _).apply_symm_apply _).symm

end TauCeti.HahnModule

namespace TauCeti.HahnModule

variable {R U V W : Type*} [CommRing R] [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {f : U →ₗ[R] V} {g : V →ₗ[R] W} (A : Type*) [Ring A] [Algebra R A]

/-- If `f, g` is exact with `g` surjective, the limit maps are exact in the middle.
Surjectivity is given by `baseChangeJetLimitMap_surjective`. -/
theorem exact_baseChangeJetLimitMap (h : Function.Exact f g) (hg : Function.Surjective g)
    (a : ℤ) :
    Function.Exact (baseChangeJetLimitMap A f a) (baseChangeJetLimitMap A g a) := by
  rw [Function.Exact.iff_of_ladder_linearEquiv (baseChangeJetLimitMap_comp_equiv A f a)
    (baseChangeJetLimitMap_comp_equiv A g a)]
  apply exact_latticeMap
  exact lTensor_exact A h hg

/-- A surjection on coefficients gives a surjection on compatible families of extended jets. -/
theorem baseChangeJetLimitMap_surjective (hg : Function.Surjective g) (a : ℤ) :
    Function.Surjective (baseChangeJetLimitMap A g a) := by
  intro y
  obtain ⟨z, rfl⟩ := (baseChangeJetLimitEquiv R W A a).surjective y
  obtain ⟨x, rfl⟩ := latticeMap_surjective (f := g.baseChange A)
    (LinearMap.lTensor_surjective A hg) a z
  exact ⟨_, LinearMap.congr_fun (baseChangeJetLimitMap_comp_equiv A g a) x⟩

/-- A splitting is preserved even if the coefficient algebra is not flat. -/
theorem baseChangeJetLimitMap_leftInverse {r : V →ₗ[R] U} (h : r.comp f = LinearMap.id)
    (a : ℤ) : Function.LeftInverse (baseChangeJetLimitMap A r a) (baseChangeJetLimitMap A f a) := by
  intro x
  rw [← LinearMap.comp_apply, ← baseChangeJetLimitMap_comp, h, baseChangeJetLimitMap_id,
    LinearMap.id_apply]

end TauCeti.HahnModule

namespace TauCeti.HahnModule

variable {S : Type*} [CommRing S] (W : Type*) [AddCommGroup W] [Module S W]
  (A : Type*) [CommRing A] [Algebra S A]

/-- Dilation on the new lattice acts by the scalar extensions of the finite dilations
on every component of the inverse limit. -/
theorem jetLimitπ_toBaseChangeJetLimit_rescale (q : Sˣ) (a : ℤ)
    (x : powerSeriesLattice A (A ⊗[S] W) a) (n : ℕ) :
    jetLimitπ S W A a n (toBaseChangeJetLimit S W A a
      (latticeRescale (A ⊗[S] W) (Units.map (algebraMap S A) q) a x)) =
    (latticeQuotientRescale W q a (a + n)).toLinearMap.baseChange A
      (jetLimitπ S W A a n (toBaseChangeJetLimit S W A a x)) := by
  apply (latticeQuotientBaseChange S W A a (a + n)).injective
  refine (latticeQuotientBaseChange_jetLimitπ_toBaseChangeJetLimit S W A a _ n).trans (Eq.trans ?_
    (latticeQuotientBaseChange_rescale W A q a (a + n) _).symm)
  rw [latticeQuotientBaseChange_jetLimitπ_toBaseChangeJetLimit, latticeJet_rescale]

/-- On a localized lattice element dilation acts on both the Laurent scalar and
the numerator by the same substitution. -/
theorem rescale_localizedCompletionEquiv_tmul_of (q : Sˣ) (a : ℤ) (p : S⸨X⸩)
    (x : powerSeriesLattice S W a) :
    rescale W q (localizedCompletionEquiv S W a (p ⊗ₜ[S⟦X⟧] AdicCompletion.of _ _ x)) =
      localizedCompletionEquiv S W a
        (LaurentSeries.rescale q p ⊗ₜ[S⟦X⟧] AdicCompletion.of _ _ (latticeRescale W q a x)) := by
  rw [localizedCompletionEquiv_tmul_of, localizedCompletionEquiv_tmul_of, rescale_smul,
    latticeRescale_apply]

end TauCeti.HahnModule
