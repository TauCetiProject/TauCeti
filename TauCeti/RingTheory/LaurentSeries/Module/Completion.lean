/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
public import TauCeti.RingTheory.LaurentSeries.Module.CoefficientWindow
public import TauCeti.RingTheory.LaurentSeries.CompleteFiltration
public import TauCeti.RingTheory.AdicCompletion.CompleteFiltration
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

open scoped PowerSeries LaurentSeries Pointwise TensorProduct
open HahnModule

namespace TauCeti.HahnModule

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
  let ι := (ofLinearEquiv R (Γ := ℤ) (V := V)).symm.toLinearMap ∘ₗ L.subtype.restrictScalars R
  have hc := (LaurentSeries.isCompleteFiltration_lattice R V a).comap ι
    ((ofLinearEquiv R).symm.injective.comp L.subtype_injective) (by
      intro y hy
      simp only [Nat.cast_zero, add_zero] at hy
      refine ⟨⟨of R y, (mem_powerSeriesLattice R V).mpr ((of_mem_lattice_iff R V).mpr hy)⟩, ?_⟩
      simp [ι])
  have he (n : ℕ) (x : L) : ι x ∈ LaurentSeries.lattice R V (a + n) ↔
      x ∈ (Ideal.span {PowerSeries.X} : Ideal R⟦X⟧) ^ n • (⊤ : Submodule R⟦X⟧ L) := by
    rw [pow_smul_top_powerSeriesLattice, Submodule.mem_comap, mem_powerSeriesLattice,
      mem_lattice_iff, LaurentSeries.mem_lattice_iff]
    simp [ι]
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


/-- A common power of the parameter clears the poles of a finite family. -/
theorem exists_X_pow_smul_mem_powerSeriesLattice {ι : Type*} [Finite ι] (a : ℤ)
    (x : ι → HahnModule ℤ R V) :
    ∃ n : ℕ, ∀ i, (PowerSeries.X ^ n : R⟦X⟧) • x i ∈ powerSeriesLattice R V a := by
  obtain ⟨b, hb⟩ := LaurentSeries.exists_forall_mem_lattice R (fun i ↦ (of R).symm (x i))
  refine ⟨(a - b).toNat, fun i ↦ powerSeriesLattice_antitone R V
    (show a ≤ b + ((a - b).toNat : ℤ) by omega) ?_⟩
  apply (X_pow_smul_mem_powerSeriesLattice_iff _ _ _).mpr
  simpa using (of_mem_lattice_iff R V).mpr (hb i)

/-- The inclusion of any lattice exhibits the Laurent series module as its localization. -/
instance isLocalizedModule_powerSeriesLattice (a : ℤ) :
    IsLocalizedModule (Submonoid.powers (PowerSeries.X : R⟦X⟧))
      (powerSeriesLattice R V a).subtype where
  map_units s := by
    rw [Module.End.isUnit_iff]
    have h := IsLocalization.map_units R⸨X⸩ s
    rw [show ⇑(algebraMap R⟦X⟧ (Module.End R⟦X⟧ (HahnModule ℤ R V)) s.val) =
      fun x ↦ s.val • x from funext (Module.algebraMap_end_apply _ _ _ _)]
    simpa only [IsScalarTower.algebraMap_smul] using
      h.smul_bijective (β := HahnModule ℤ R V)
  surj y := by
    obtain ⟨n, hn⟩ := exists_X_pow_smul_mem_powerSeriesLattice R V a (fun _ : Unit ↦ y)
    exact ⟨(⟨_, hn ()⟩, ⟨_, n, rfl⟩), rfl⟩
  exists_of_eq h := ⟨1, congrArg (fun x ↦ (1 : Submonoid.powers (PowerSeries.X : R⟦X⟧)) • x)
    ((powerSeriesLattice R V a).subtype_injective h)⟩

/-- Localizing the adic completion of any lattice gives all module-valued Laurent series. -/
noncomputable def localizedCompletionEquiv (a : ℤ) :
    R⸨X⸩ ⊗[R⟦X⟧] AdicCompletion (Ideal.span {PowerSeries.X} : Ideal R⟦X⟧)
      (powerSeriesLattice R V a) ≃ₗ[R⸨X⸩] HahnModule ℤ R V :=
  (IsLocalizedModule.isBaseChange (Submonoid.powers (PowerSeries.X : R⟦X⟧)) R⸨X⸩
    ((powerSeriesLattice R V a).subtype ∘ₗ
      (AdicCompletion.ofLinearEquiv (Ideal.span {PowerSeries.X} : Ideal R⟦X⟧)
        (powerSeriesLattice R V a)).symm.toLinearMap)).equiv

/-- On a lattice element the comparison is Laurent scalar multiplication. -/
@[simp]
theorem localizedCompletionEquiv_tmul_of (a : ℤ) (p : R⸨X⸩) (x : powerSeriesLattice R V a) :
    localizedCompletionEquiv R V a (p ⊗ₜ[R⟦X⟧] AdicCompletion.of _ _ x) = p • x.val := by
  rw [localizedCompletionEquiv, IsBaseChange.equiv_tmul, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, AdicCompletion.ofLinearEquiv_symm_of, Submodule.subtype_apply]

/-- The window of length `n` starting at `a` of an element of the lattice. -/
noncomputable def latticeJet (a : ℤ) (n : ℕ) :
    powerSeriesLattice R V a →ₗ[R] latticeQuotient R V a (a + n) :=
  ((lattice R V (a+n)).comap (lattice R V a).subtype).mkQ ∘ₗ
    (LinearEquiv.ofEq _ _ (restrictScalars_powerSeriesLattice R V a)).toLinearMap

/-- The finite window is represented by the same underlying Laurent series. -/
theorem latticeJet_apply (a : ℤ) (n : ℕ) (x : powerSeriesLattice R V a) :
    latticeJet R V a n x = Submodule.Quotient.mk (⟨x.val,
      (mem_powerSeriesLattice R V).mp x.property⟩ : lattice R V a) := by
  exact congrArg Submodule.Quotient.mk (Subtype.ext
    (LinearEquiv.coe_ofEq_apply (restrictScalars_powerSeriesLattice R V a) x))

/-- Every finite window is represented by a series in the lattice. -/
theorem latticeJet_surjective (a : ℤ) (n : ℕ) :
    Function.Surjective (latticeJet R V a n) :=
  (Submodule.mkQ_surjective _).comp
    (LinearEquiv.ofEq _ _ (restrictScalars_powerSeriesLattice R V a)).surjective

@[simp]
theorem latticeQuotientProjection_latticeJet (a : ℤ) {m n : ℕ} (h : a + m ≤ a + n)
    (x : powerSeriesLattice R V a) :
    latticeQuotientProjection R V a h (latticeJet R V a n x) = latticeJet R V a m x := by
  rw [latticeJet_apply, latticeJet_apply, latticeQuotientProjection_mk]

/-- Equality of finite jets is congruence modulo the corresponding power of `X`. -/
theorem latticeJet_eq_iff (a : ℤ) (n : ℕ) (x y : powerSeriesLattice R V a) :
    latticeJet R V a n x = latticeJet R V a n y ↔
      x ≡ y [SMOD ((Ideal.span {PowerSeries.X} : Ideal R⟦X⟧) ^ n • ⊤ :
        Submodule R⟦X⟧ (powerSeriesLattice R V a))] := by
  rw [SModEq.sub_mem, pow_smul_top_powerSeriesLattice, Submodule.mem_comap,
    Submodule.subtype_apply, mem_powerSeriesLattice]
  rw [latticeJet_apply, latticeJet_apply, Submodule.Quotient.eq, Submodule.mem_comap,
    Submodule.subtype_apply, Submodule.coe_sub, Submodule.coe_sub]

/-- A compatible family of finite windows determines a unique lattice element. -/
theorem existsUnique_latticeJet (a : ℤ) (q : ∀ n : ℕ, latticeQuotient R V a (a + n))
    (hq : ∀ m n : ℕ, ∀ h : m ≤ n, latticeQuotientProjection R V a
      (show a + (m : ℤ) ≤ a + n by omega) (q n) = q m) :
    ∃! x : powerSeriesLattice R V a, ∀ n, latticeJet R V a n x = q n := by
  choose x hx using fun n ↦ latticeJet_surjective R V a n (q n)
  obtain ⟨y, hy⟩ := IsPrecomplete.prec' (I := (Ideal.span {PowerSeries.X} : Ideal R⟦X⟧))
    x fun {m n} h ↦ by
      rw [← latticeJet_eq_iff, hx m, ← hq m n h, ← hx n, latticeQuotientProjection_latticeJet]
  have he (n : ℕ) : latticeJet R V a n y = q n :=
    ((latticeJet_eq_iff R V a n _ _).mpr (hy n).symm).trans (hx n)
  refine ⟨y, he, fun z hz ↦ sub_eq_zero.mp ?_⟩
  apply IsHausdorff.haus' (I := (Ideal.span {PowerSeries.X} : Ideal R⟦X⟧))
  intro n
  rw [← latticeJet_eq_iff, map_sub, he, hz, sub_self, map_zero]

/-- Extend scalars on every finite window, then take the limit. No flatness is required. -/
theorem existsUnique_baseChange_latticeJet (A : Type*) [CommRing A] [Algebra R A] (a : ℤ)
    (q : ∀ n : ℕ, A ⊗[R] latticeQuotient R V a (a + n))
    (hq : ∀ m n : ℕ, ∀ h : m ≤ n, (latticeQuotientProjection R V a
      (show a + (m : ℤ) ≤ a + n by omega)).baseChange A (q n) = q m) :
    ∃! x : powerSeriesLattice A (A ⊗[R] V) a, ∀ n,
      latticeJet A (A ⊗[R] V) a n x = latticeQuotientBaseChange R V A a (a + n) (q n) := by
  apply existsUnique_latticeJet
  intro m n h
  rw [← latticeQuotientBaseChange_projection, hq m n h]

open CategoryTheory Opposite

variable (A : Type*) [CommRing A] [Algebra R A]

/-- The tower obtained by extending scalars separately on every finite coefficient window. -/
@[expose] noncomputable def baseChangeJetTower (a : ℤ) : ModuleTower A where
  obj n := ModuleCat.of A (A ⊗[R] latticeQuotient R V a (a + (n.unop : ℤ)))
  map {m n} f := ModuleCat.ofHom ((latticeQuotientProjection R V a
    (show a + (n.unop : ℤ) ≤ a + (m.unop : ℤ) by have := leOfHom f.unop; omega)).baseChange A)
  map_id n := by
    rw [latticeQuotientProjection_refl, LinearMap.baseChange_id]
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    simp only [ModuleCat.hom_ofHom, ModuleCat.hom_comp, ← LinearMap.baseChange_comp,
      latticeQuotientProjection_comp]


/-- Truncating a series over the new coefficients gives a compatible family of tensors. -/
noncomputable def toBaseChangeJetLimit (a : ℤ) :
    powerSeriesLattice A (A ⊗[R] V) a →ₗ[A] (baseChangeJetTower R V A a).lim :=
  (baseChangeJetTower R V A a).limLift (fun n ↦
    (latticeQuotientBaseChange R V A a (a + n)).symm.toLinearMap ∘ₗ
      latticeJet A (A ⊗[R] V) a n) (by
        intro n
        apply LinearMap.ext
        intro x
        rw [ModuleTower.transition_def]
        -- Write the transition in the underlying tensor modules of the two tower terms.
        change (latticeQuotientProjection R V a
          (show a + (n : ℤ) ≤ a + ↑(n + 1 : ℕ) by omega)).baseChange A
          ((latticeQuotientBaseChange R V A a (a + ↑(n + 1 : ℕ))).symm
            (latticeJet A (A ⊗[R] V) a (n + 1) x)) =
          (latticeQuotientBaseChange R V A a (a + n)).symm (latticeJet A (A ⊗[R] V) a n x)
        apply (latticeQuotientBaseChange R V A a (a + n)).injective
        rw [latticeQuotientBaseChange_projection, LinearEquiv.apply_symm_apply,
          latticeQuotientProjection_latticeJet, LinearEquiv.apply_symm_apply])

/-- Each component of the comparison is the original finite base change comparison. -/
theorem toBaseChangeJetLimit_apply (a : ℤ) (x : powerSeriesLattice A (A ⊗[R] V) a) (n : ℕ) :
    latticeQuotientBaseChange R V A a (a + n)
      ((baseChangeJetTower R V A a).limπ n (toBaseChangeJetLimit R V A a x)) =
      latticeJet A (A ⊗[R] V) a n x := by
  rw [toBaseChangeJetLimit, ModuleTower.limπ_apply, ModuleTower.coe_limLift_apply]
  exact LinearEquiv.apply_symm_apply _ _

@[simp]
theorem toBaseChangeJetLimit_val (a : ℤ) (x : powerSeriesLattice A (A ⊗[R] V) a) (n : ℕ) :
    latticeQuotientBaseChange R V A a (a + n) ((toBaseChangeJetLimit R V A a x).val n) =
      latticeJet A (A ⊗[R] V) a n x := by
  rw [← ModuleTower.limπ_apply, toBaseChangeJetLimit_apply]

/-- Finite base change followed by the inverse limit recovers the lattice over the new ring. -/
theorem bijective_toBaseChangeJetLimit (a : ℤ) :
    Function.Bijective (toBaseChangeJetLimit R V A a) := by
  have H (q : (baseChangeJetTower R V A a).lim) :
      ∃! x, ∀ n : ℕ, latticeJet A (A ⊗[R] V) a n x =
        latticeQuotientBaseChange R V A a (a+n) ((baseChangeJetTower R V A a).limπ n q) := by
    apply existsUnique_baseChange_latticeJet
    intro m n h
    have e := LinearMap.congr_fun ((baseChangeJetTower R V A a).transitionOfLE_comp_limπ h) q
    rw [LinearMap.comp_apply, ModuleTower.transitionOfLE_def] at e
    exact e
  constructor
  · intro x y he
    apply (H (toBaseChangeJetLimit R V A a x)).unique
    · intro n; rw [toBaseChangeJetLimit_apply]
    · intro n; rw [he, toBaseChangeJetLimit_apply]
  intro q
  obtain ⟨x, hx, _⟩ := H q
  refine ⟨x, (baseChangeJetTower R V A a).lim_ext fun n ↦ ?_⟩
  apply (latticeQuotientBaseChange R V A a (a+n)).injective
  rw [toBaseChangeJetLimit_apply, hx]

/-- Linear comparison of the new lattice with the limit of the extended finite jets. -/
noncomputable def baseChangeJetLimitEquiv (a : ℤ) :
    powerSeriesLattice A (A ⊗[R] V) a ≃ₗ[A] (baseChangeJetTower R V A a).lim :=
  LinearEquiv.ofBijective _ (bijective_toBaseChangeJetLimit R V A a)

@[simp]
theorem baseChangeJetLimitEquiv_apply (a : ℤ) (x : powerSeriesLattice A (A ⊗[R] V) a) :
    baseChangeJetLimitEquiv R V A a x = toBaseChangeJetLimit R V A a x := (rfl)

/-- Recover the finite windows of the series reconstructed from a compatible family. -/
@[simp]
theorem latticeJet_baseChangeJetLimitEquiv_symm (a : ℤ)
    (q : (baseChangeJetTower R V A a).lim) (n : ℕ) :
    latticeJet A (A ⊗[R] V) a n ((baseChangeJetLimitEquiv R V A a).symm q) =
      latticeQuotientBaseChange R V A a (a + n) ((baseChangeJetTower R V A a).limπ n q) := by
  rw [← toBaseChangeJetLimit_apply, ← baseChangeJetLimitEquiv_apply,
    LinearEquiv.apply_symm_apply]

/-- Passing to a window respects the full power series action. -/
theorem latticeJet_smul (a : ℤ) (n : ℕ) (p : R⟦X⟧) (x : powerSeriesLattice R V a) :
    latticeJet R V a n (p • x) = p • latticeJet R V a n x := by
  rw [latticeJet_apply, latticeJet_apply, smul_latticeQuotient_mk]
  rfl

/-- Multiplication by the parameter corresponds to the finite shifts after base change. -/
theorem toBaseChangeJetLimit_X_smul (a : ℤ) (x : powerSeriesLattice A (A ⊗[R] V) a) (n : ℕ) :
    (baseChangeJetTower R V A a).limπ n
      (toBaseChangeJetLimit R V A a ((PowerSeries.X : A⟦X⟧) • x)) =
    (latticeQuotientShift R V a (a + n)).baseChange A
      ((baseChangeJetTower R V A a).limπ n (toBaseChangeJetLimit R V A a x)) := by
  apply (latticeQuotientBaseChange R V A a (a + n)).injective
  refine (toBaseChangeJetLimit_apply R V A a _ n).trans (Eq.trans ?_
    (latticeQuotientBaseChange_shift R V A a (a + n) _).symm)
  rw [toBaseChangeJetLimit_apply, latticeJet_smul, latticeQuotientShift_apply]

variable {R V A}

/-- Passing to a jet commutes with coefficient maps. -/
theorem latticeJet_map {W : Type*} [AddCommGroup W] [Module R W] (f : V →ₗ[R] W)
    (a : ℤ) (n : ℕ) (x : powerSeriesLattice R V a) :
    latticeJet R W a n (latticeMap f a x) =
      latticeQuotientMap f a (a + n) (latticeJet R V a n x) := by
  apply (latticeQuotientEquiv R W a (a + n)).injective
  funext k
  rw [latticeQuotientEquiv_map, latticeJet_apply, latticeJet_apply,
    latticeQuotientEquiv_mk, latticeQuotientEquiv_mk]
  simp only [latticeMap_apply, LinearMap.coeff_hahnModuleMap]

section Maps

variable (A) {W : Type*} [AddCommGroup W] [Module R W]

/-- The completed comparison is natural in the coefficient module at every level. -/
theorem toBaseChangeJetLimit_map (f : V →ₗ[R] W) (a : ℤ)
    (x : powerSeriesLattice A (A ⊗[R] V) a) (n : ℕ) :
    (baseChangeJetTower R W A a).limπ n (toBaseChangeJetLimit R W A a
      (latticeMap (f.baseChange A) a x)) =
    (latticeQuotientMap f a (a + n)).baseChange A
      ((baseChangeJetTower R V A a).limπ n (toBaseChangeJetLimit R V A a x)) := by
  apply (latticeQuotientBaseChange R W A a (a + n)).injective
  refine (toBaseChangeJetLimit_apply R W A a _ n).trans (Eq.trans ?_
    (latticeQuotientBaseChange_map A f a (a + n) _).symm)
  rw [toBaseChangeJetLimit_apply, latticeJet_map]

/-- The map of completed modules obtained from a coefficient map on all the jets. -/
noncomputable def baseChangeJetLimitMap (f : V →ₗ[R] W) (a : ℤ) :
    (baseChangeJetTower R V A a).lim →ₗ[A] (baseChangeJetTower R W A a).lim :=
  (toBaseChangeJetLimit R W A a).comp ((latticeMap (f.baseChange A) a).comp
    (baseChangeJetLimitEquiv R V A a).symm.toLinearMap)

/-- On each projection this is exactly the scalar extension of the finite map. -/
theorem limπ_baseChangeJetLimitMap (f : V →ₗ[R] W) (a : ℤ)
    (x : (baseChangeJetTower R V A a).lim) (n : ℕ) :
    (baseChangeJetTower R W A a).limπ n (baseChangeJetLimitMap A f a x) =
      (latticeQuotientMap f a (a + n)).baseChange A ((baseChangeJetTower R V A a).limπ n x) := by
  rw [baseChangeJetLimitMap, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, toBaseChangeJetLimit_map,
    ← baseChangeJetLimitEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The comparison carries the extended lattice map to the induced map on limits. -/
theorem baseChangeJetLimitMap_comp_equiv (f : V →ₗ[R] W) (a : ℤ) :
    (baseChangeJetLimitMap A f a).comp (baseChangeJetLimitEquiv R V A a).toLinearMap =
      (baseChangeJetLimitEquiv R W A a).toLinearMap.comp (latticeMap (f.baseChange A) a) := by
  ext x : 1
  simp only [baseChangeJetLimitMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, ← baseChangeJetLimitEquiv_apply]

/-- Iterating coefficient maps on the limit agrees with mapping their composite. -/
theorem baseChangeJetLimitMap_comp {U : Type*} [AddCommGroup U] [Module R U]
    (g : W →ₗ[R] U) (f : V →ₗ[R] W) (a : ℤ) :
    baseChangeJetLimitMap A (g.comp f) a =
      (baseChangeJetLimitMap A g a).comp (baseChangeJetLimitMap A f a) := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [baseChangeJetLimitMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ← baseChangeJetLimitEquiv_apply, LinearEquiv.symm_apply_apply, LinearMap.baseChange_comp,
    latticeMap_comp]

@[simp]
theorem baseChangeJetLimitMap_id (a : ℤ) :
    baseChangeJetLimitMap A (LinearMap.id : V →ₗ[R] V) a = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [baseChangeJetLimitMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ← baseChangeJetLimitEquiv_apply, LinearMap.baseChange_id, latticeMap_id, LinearMap.id_apply,
    LinearEquiv.apply_symm_apply]

end Maps

variable (R V A)

open TensorProduct.AlgebraTensorModule

variable (B : Type*) [CommRing B] [Algebra A B] [Algebra R B] [IsScalarTower R A B]

/-- Each component of the completed comparison respects a tower of coefficient rings. -/
theorem toBaseChangeJetLimit_trans (a : ℤ)
    (x : powerSeriesLattice B (B ⊗[A] (A ⊗[R] V)) a) (n : ℕ) :
    (baseChangeJetTower R V B a).limπ n (toBaseChangeJetLimit R V B a
      (latticeMap (cancelBaseChange R A B B V).toLinearMap a x)) =
    cancelBaseChange R A B B (latticeQuotient R V a (a + n))
      (((latticeQuotientBaseChange R V A a (a + n)).baseChange A B _ _).symm
        ((baseChangeJetTower A (A ⊗[R] V) B a).limπ n
          (toBaseChangeJetLimit A (A ⊗[R] V) B a x))) := by
  apply (latticeQuotientBaseChange R V B a (a + n)).injective
  rw [toBaseChangeJetLimit_apply, ← latticeQuotientBaseChange_trans R V A B, latticeJet_map]
  refine congrArg (latticeQuotientMap _ _ _)
    ((toBaseChangeJetLimit_apply A (A ⊗[R] V) B a x n).symm.trans ?_)
  exact congrArg (latticeQuotientBaseChange A (A ⊗[R] V) B a (a + n))
    (((latticeQuotientBaseChange R V A a (a + n)).baseChange A B _ _).apply_symm_apply _).symm

end TauCeti.HahnModule

namespace TauCeti.HahnModule

variable {R U V W : Type*} [CommRing R] [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {f : U →ₗ[R] V} {g : V →ₗ[R] W} (A : Type*) [CommRing A] [Algebra R A]

/-- The limit of the extended windows preserves right exact sequences for any algebra. -/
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
