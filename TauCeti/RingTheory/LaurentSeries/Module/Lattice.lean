/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Lattice
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.RingTheory.PowerSeries.PiTopology
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.Topology.Algebra.OpenMapping.Complete

/-!
# Power-series lattices in module-valued Laurent series

Convolution makes `HahnModule ℤ R V` a module over `R⟦X⟧`. The series whose coefficients
vanish below `a` form a power-series submodule `powerSeriesLattice R V a`, with underlying
`R`-submodule `TauCeti.HahnModule.lattice R V a`. Multiplication by the invertible Laurent
monomial `X^k` identifies the lattice at `a` with the lattice at `a + k`.

In particular, multiplication by `X^n` takes `U_a(V)` onto `U_(a+n)(V)`. Thus the lattice
filtration is the `X`-adic filtration on every fixed lattice, and its finite-jet quotients
inherit the power-series action. No freeness or finite-dimensionality of `V` is needed.

The map `LinearMap.powerSeriesLatticeMap` makes each lattice functorial in the coefficient module.

For the topology in which the lattices form a basis of neighbourhoods of zero, `R⟦X⟧` with the
`X`-adic topology is an open topological subspace of `HahnModule ℤ R R`
(`HahnModule.isOpenEmbedding_of_coe_powerSeries`). So every continuous action of `R⸨X⸩`
restricts to a continuous action of `R⟦X⟧` (`Continuous.continuousSMul_compHom_ofPowerSeries`),
and each Laurent series acts continuously (`Continuous.continuousConstSMul_laurentSeries`).
A continuous `R⸨X⸩`-linear map out of `HahnModule ℤ R V` to a Hausdorff module is open as soon as
the closure of the image of one lattice is a neighbourhood of zero
(`LinearMap.isOpenMap_of_closure_image_lattice_mem_nhds`).
A continuous `R`-linear map to a Hausdorff module which commutes with multiplication by `X` is
`R⸨X⸩`-linear, if in both modules `f • m` is continuous in the Laurent series `f` for every `m`
(`ContinuousLinearMap.map_laurentSeries_smul`).
-/

public section

open scoped LaurentSeries PowerSeries Pointwise

namespace HahnModule

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- Power series act on module-valued Laurent series by their scalar Laurent-series images. -/
noncomputable instance powerSeriesModule : Module R⟦X⟧ (HahnModule ℤ R V) :=
  Module.compHom _ (HahnSeries.ofPowerSeries ℤ R)

/-- The power-series action is convolution through the power-series inclusion. -/
theorem powerSeries_smul (p : R⟦X⟧) (f : HahnModule ℤ R V) :
    p • f = (p : R⸨X⸩) • f := rfl

/-- Constant power series act by the original coefficient action. -/
@[simp]
theorem C_smul (r : R) (f : HahnModule ℤ R V) : PowerSeries.C r • f = r • f := by
  rw [powerSeries_smul, PowerSeries.coe_C, HahnSeries.C_apply, single_zero_smul_eq_smul]
  -- `instBaseModule` uses the coefficient action transported from `V⟦ℤ⟧`;
  -- the action in `single_zero_smul_eq_smul` uses its underlying `SMulWithZero` instance.
  rfl

instance powerSeriesScalarTower : IsScalarTower R R⟦X⟧ (HahnModule ℤ R V) where
  smul_assoc r p f := by
    rw [powerSeries_smul, powerSeries_smul, PowerSeries.coe_smul, smul_assoc]

open HahnSeries in
/-- The coefficient of `p X ^ a v` at `a + k` is the `k`-th coefficient of `p` times `v`. -/
@[simp]
theorem coeff_powerSeries_smul_single_add (p : R⟦X⟧) (a : ℤ) (v : V) (k : ℕ) :
    ((of R).symm (p • of R (single a v))).coeff (a + k) = PowerSeries.coeff k p • v := by
  have hv := single_smul_single a 0 (1 : R) v
  rw [add_zero, one_smul] at hv
  rw [powerSeries_smul, ← hv, smul_smul]
  simp [add_comm a, coeff_mul_single_add]

open HahnSeries in
/-- Multiplying by `X ^ k` shifts a monomial `X ^ a v` to `X ^ (a + k) v`. -/
@[simp]
theorem X_pow_smul_single (k : ℕ) (a : ℤ) (v : V) :
    (PowerSeries.X ^ k : R⟦X⟧) • of R (single a v) = of R (single (a + k) v) := by
  simp [powerSeries_smul, single_smul_single, add_comm a]

end HahnModule

namespace HahnModule

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- The power-series action is compatible with the full Laurent-series action. -/
instance powerSeriesLaurentSeriesScalarTower :
    IsScalarTower R⟦X⟧ R⸨X⸩ (HahnModule ℤ R V) where
  smul_assoc p f g := by
    simp only [powerSeries_smul, Algebra.smul_def, LaurentSeries.coe_algebraMap, mul_smul]

end HahnModule

namespace TauCeti.HahnModule

open _root_.HahnModule HahnSeries

section Semiring

variable (R V : Type*) [Semiring R] [AddCommMonoid V] [Module R V]

/-- The power-series submodule `U_a(V)` of module-valued Laurent series vanishing below `a`. -/
noncomputable def powerSeriesLattice (a : ℤ) : Submodule R⟦X⟧ (HahnModule ℤ R V) where
  carrier := lattice R V a
  zero_mem' := (lattice R V a).zero_mem
  add_mem' := (lattice R V a).add_mem
  smul_mem' p f hf := by
    rw [_root_.HahnModule.powerSeries_smul]
    simpa using smul_mem_lattice (LaurentSeries.coe_powerSeries_mem_lattice_zero p) hf

/-- The power-series lattice has the same elements as the coefficient-linear lattice. -/
@[simp]
theorem mem_powerSeriesLattice {a : ℤ} {f : HahnModule ℤ R V} :
    f ∈ powerSeriesLattice R V a ↔ f ∈ lattice R V a := Iff.rfl

/-- Restricting the power-series lattice to coefficient scalars recovers the original lattice. -/
@[simp]
theorem restrictScalars_powerSeriesLattice (a : ℤ) :
    (powerSeriesLattice R V a).restrictScalars R = lattice R V a := (rfl)

/-- The power-series lattices decrease with their exponent bound. -/
theorem powerSeriesLattice_antitone : Antitone (powerSeriesLattice R V) :=
  fun _ _ h _ hf ↦ lattice_antitone R V h hf

/-- The series `p v Xⁿ` lies in `U_a(V)` once `a ≤ n`. -/
theorem powerSeries_smul_of_single_mem_lattice (p : R⟦X⟧) {a n : ℤ} (h : a ≤ n) (v : V) :
    p • of R (single n v) ∈ lattice R V a :=
  (powerSeriesLattice R V a).smul_mem p (of_single_mem_lattice R V h v)

end Semiring

end TauCeti.HahnModule

namespace HahnModule

open TauCeti.HahnModule

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- Multiplying by a power of `X` translates the power-series lattice bound. -/
theorem X_pow_smul_mem_powerSeriesLattice_iff (a : ℤ) (n : ℕ) (f : HahnModule ℤ R V) :
    (PowerSeries.X ^ n : R⟦X⟧) • f ∈ powerSeriesLattice R V (a + n) ↔
      f ∈ powerSeriesLattice R V a := by
  rw [_root_.HahnModule.powerSeries_smul, HahnSeries.ofPowerSeries_X_pow]
  simp only [mem_powerSeriesLattice, single_smul_mem_lattice_iff]

end HahnModule

namespace TauCeti.HahnModule

open _root_.HahnModule HahnSeries

section Semiring

variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- Laurent-monomial multiplication identifies any two shifted power-series lattices. -/
noncomputable def powerSeriesLatticeShift (a k : ℤ) :
    powerSeriesLattice R V a ≃ₗ[R⟦X⟧] powerSeriesLattice R V (a + k) where
  toFun f := ⟨single k 1 • f.val, by
    simpa only [mem_powerSeriesLattice] using (single_smul_mem_lattice_iff k a f.val).2 f.property⟩
  invFun f := ⟨single (-k) 1 • f.val, by
    have h := (single_smul_mem_lattice_iff (-k) (a + k) f.val).2 f.property
    simpa only [mem_powerSeriesLattice, add_neg_cancel_right] using h⟩
  left_inv f := Subtype.ext (single_neg_smul_single_smul k f.val)
  right_inv f := Subtype.ext (by
    simpa using single_neg_smul_single_smul (-k) f.val)
  map_add' f g := Subtype.ext (_root_.smul_add _ _ _)
  map_smul' p f := Subtype.ext (by
    simp only [Submodule.coe_smul_of_tower, _root_.HahnModule.powerSeries_smul]
    rw [← mul_smul, ← mul_smul, RingHom.id_apply, ((p : R⸨X⸩).commute_single_one k).eq])

/-- The lattice-shift equivalence acts by the specified Laurent monomial. -/
@[simp]
theorem powerSeriesLatticeShift_apply (a k : ℤ) (f : powerSeriesLattice R V a) :
    (powerSeriesLatticeShift a k f : HahnModule ℤ R V) =
      single k (1 : R) • (f : HahnModule ℤ R V) :=
  (rfl)

/-- The inverse lattice-shift equivalence acts by the inverse Laurent monomial. -/
@[simp]
theorem powerSeriesLatticeShift_symm_apply (a k : ℤ)
    (f : powerSeriesLattice R V (a + k)) :
    ((powerSeriesLatticeShift a k).symm f : HahnModule ℤ R V) =
      single (-k) (1 : R) • (f : HahnModule ℤ R V) :=
  (rfl)

variable (R V)

/-- A common power of the parameter clears the poles of a finite family. -/
theorem exists_X_pow_smul_mem_powerSeriesLattice {ι : Type*} [Finite ι] (a : ℤ)
    (x : ι → HahnModule ℤ R V) :
    ∃ n : ℕ, ∀ i, (PowerSeries.X ^ n : R⟦X⟧) • x i ∈ powerSeriesLattice R V a := by
  obtain ⟨b, hb⟩ := LaurentSeries.exists_forall_mem_lattice R (fun i ↦ (of R).symm (x i))
  refine ⟨(a - b).toNat, fun i ↦ powerSeriesLattice_antitone R V
    (show a ≤ b + ((a - b).toNat : ℤ) by omega) ?_⟩
  apply (X_pow_smul_mem_powerSeriesLattice_iff _ _ _).mpr
  simpa using (of_mem_lattice_iff R V).mpr (hb i)

end Semiring

section CommSemiring

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- Multiplication by `X^n` carries a lattice onto the lattice shifted by `n`. -/
theorem X_pow_smul_powerSeriesLattice (a : ℤ) (n : ℕ) :
    (PowerSeries.X ^ n : R⟦X⟧) • powerSeriesLattice R V a =
      powerSeriesLattice R V (a + n) := by
  ext f
  rw [Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact (X_pow_smul_mem_powerSeriesLattice_iff a n g).2 hg
  · intro hf
    let g := (powerSeriesLatticeShift a (n : ℤ)).symm ⟨f, hf⟩
    refine ⟨g.val, g.property, ?_⟩
    have h := congrArg Subtype.val ((powerSeriesLatticeShift a (n : ℤ)).apply_symm_apply ⟨f, hf⟩)
    rw [_root_.HahnModule.powerSeries_smul, HahnSeries.ofPowerSeries_X_pow]
    simpa only [powerSeriesLatticeShift_apply] using h

end CommSemiring

section Ring

variable (R V : Type*) [Ring R] [AddCommGroup V] [Module R V]

/-- Finite jets retain the power-series action on the lattices. The underlying quotient
and its coefficient-ring module structure are the existing `latticeQuotient`. -/
noncomputable instance latticeQuotientPowerSeriesModule (a b : ℤ) :
    Module R⟦X⟧ (latticeQuotient R V a b) :=
  -- Restriction of scalars does not change the underlying additive quotient.
  inferInstanceAs (Module R⟦X⟧ (powerSeriesLattice R V a ⧸
    (powerSeriesLattice R V b).comap (powerSeriesLattice R V a).subtype))

/-- The power-series action on jets extends their coefficient-ring action. -/
instance latticeQuotientPowerSeriesScalarTower (a b : ℤ) :
    IsScalarTower R R⟦X⟧ (latticeQuotient R V a b) :=
  inferInstanceAs (IsScalarTower R R⟦X⟧ (powerSeriesLattice R V a ⧸
    (powerSeriesLattice R V b).comap (powerSeriesLattice R V a).subtype))

/-- The power-series action on a finite jet can be computed on any representative. -/
@[simp]
theorem smul_latticeQuotient_mk (a b : ℤ) (p : R⟦X⟧) (f : lattice R V a) :
    p • (Submodule.Quotient.mk f : latticeQuotient R V a b) =
      Submodule.Quotient.mk ⟨p • (f : HahnModule ℤ R V),
        (mem_powerSeriesLattice R V).mp ((powerSeriesLattice R V a).smul_mem p
          ((mem_powerSeriesLattice R V).mpr f.property))⟩ := (rfl)

/-- Constant power series act on finite jets by the original coefficient action. -/
@[simp]
theorem C_smul_latticeQuotient (a b : ℤ) (r : R) (q : latticeQuotient R V a b) :
    PowerSeries.C r • q = r • q := by
  induction q using Submodule.Quotient.induction_on with
  | _ f =>
    rw [smul_latticeQuotient_mk, ← Submodule.Quotient.mk_smul]
    congr 1
    exact Subtype.ext (_root_.HahnModule.C_smul r f.val)

/-- A jet on `[a,b)` is killed by `X^n` whenever `b ≤ a + n`. -/
theorem X_pow_smul_latticeQuotient_eq_zero (a b : ℤ) (n : ℕ) (h : b ≤ a + n)
    (f : latticeQuotient R V a b) : (PowerSeries.X ^ n : R⟦X⟧) • f = 0 := by
  induction f using Submodule.Quotient.induction_on with
  | _ f =>
    rw [smul_latticeQuotient_mk, Submodule.Quotient.mk_eq_zero]
    rw [Submodule.mem_comap, Submodule.subtype_apply, ← mem_powerSeriesLattice]
    exact powerSeriesLattice_antitone R V h
      ((X_pow_smul_mem_powerSeriesLattice_iff a n f.val).2
        ((mem_powerSeriesLattice R V).mpr f.property))

/-- Truncated multiplication by the central series `X` on a finite Laurent window
over an arbitrary coefficient ring. -/
noncomputable def latticeQuotientShift (a b : ℤ) : Module.End R (latticeQuotient R V a b) :=
  (Module.End.smulLeft (M := latticeQuotient R V a b) (PowerSeries.X : R⟦X⟧)
    (Semigroup.mem_center_iff.mpr fun p ↦ (PowerSeries.commute_X p).eq)).restrictScalars R

/-- The truncated shift is the inherited power-series action. -/
theorem latticeQuotientShift_apply (a b : ℤ) (q : latticeQuotient R V a b) :
    latticeQuotientShift R V a b q = (PowerSeries.X : R⟦X⟧) • q := (rfl)

/-- The coefficient of the truncated shift is the preceding coefficient, or zero at the
bottom of the window. -/
@[simp]
theorem latticeQuotientEquiv_shift (q : latticeQuotient R V a b) (k : Finset.Ico a b) :
    latticeQuotientEquiv R V a b (latticeQuotientShift R V a b q) k =
      if hk : a ≤ (k : ℤ) - 1 then
        latticeQuotientEquiv R V a b q
          ⟨(k : ℤ) - 1, Finset.mem_Ico.mpr
            ⟨hk, by have := (Finset.mem_Ico.mp k.property).2; omega⟩⟩
      else 0 := by
  induction q using Submodule.Quotient.induction_on with
  | _ f =>
    simp only [latticeQuotientShift_apply, smul_latticeQuotient_mk, latticeQuotientEquiv_mk]
    rw [_root_.HahnModule.powerSeries_smul, HahnSeries.ofPowerSeries_X]
    have hc := coeff_single_smul_vadd (r := (1 : R)) (x := f.val)
      (b := (1 : ℤ)) (a := (k : ℤ) - 1)
    simp only [vadd_eq_add, one_smul] at hc
    have hkadd : (1 : ℤ) + ((k : ℤ) - 1) = k := by omega
    rw [hkadd] at hc
    rw [hc]
    split_ifs with hk
    · rfl
    · exact (mem_lattice_iff R V).mp f.property _ (by omega)

/-- Multiplication by `X` takes the class of `v Xᵏ` to the class of `v X^(k+1)`,
including when the latter monomial lies beyond the upper cut. -/
@[simp]
theorem latticeQuotientShift_mk_single {k : ℤ} (h : a ≤ k) (v : V) :
    latticeQuotientShift R V a b
        (Submodule.Quotient.mk ⟨of R (HahnSeries.single k v), of_single_mem_lattice R V h v⟩) =
      Submodule.Quotient.mk ⟨of R (HahnSeries.single (k + 1) v),
        of_single_mem_lattice R V (by omega : a ≤ k + 1) v⟩ := by
  rw [latticeQuotientShift_apply, smul_latticeQuotient_mk]
  congr 1
  apply Subtype.ext
  simpa using _root_.HahnModule.X_pow_smul_single (R := R) 1 k v

/-- A window of width at most one has zero truncated shift. -/
theorem latticeQuotientShift_eq_zero_of_le {a b : ℤ} (h : b ≤ a + 1) :
    latticeQuotientShift R V a b = 0 := by
  apply LinearMap.ext
  intro q
  simpa only [latticeQuotientShift_apply, pow_one, LinearMap.zero_apply] using
    X_pow_smul_latticeQuotient_eq_zero R V a b 1 h q

/-- A one-degree window has zero truncated shift. -/
@[simp]
theorem latticeQuotientShift_add_one_eq_zero (a : ℤ) :
    latticeQuotientShift R V a (a + 1) = 0 :=
  latticeQuotientShift_eq_zero_of_le R V le_rfl

end Ring

end TauCeti.HahnModule

namespace LinearMap

open TauCeti.HahnModule HahnModule

variable {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] (f : V →ₗ[R] W)

/-- Coefficientwise linear maps commute with the power series action. -/
@[simp]
theorem hahnModuleMap_powerSeries_smul (p : R⟦X⟧) (x : HahnModule ℤ R V) :
    f.hahnModuleMap (p • x) = p • f.hahnModuleMap x := by
  rw [powerSeries_smul, powerSeries_smul, hahnModuleMap_smul]

/-- Apply a coefficient map on the lattice with lower bound `a`. -/
noncomputable def powerSeriesLatticeMap (a : ℤ) :
    powerSeriesLattice R V a →ₗ[R⟦X⟧] powerSeriesLattice R W a where
  toFun x := ⟨f.hahnModuleMap x.val, (mem_powerSeriesLattice R W).mpr
    (f.hahnModuleMap_mem_lattice ((mem_powerSeriesLattice R V).mp x.property))⟩
  map_add' x y := Subtype.ext (map_add f.hahnModuleMap x.val y.val)
  map_smul' r x := by
    apply Subtype.ext
    exact f.hahnModuleMap_powerSeries_smul r x.val

@[simp]
theorem powerSeriesLatticeMap_apply (a : ℤ) (x : powerSeriesLattice R V a) :
    (powerSeriesLatticeMap f a x).val = f.hahnModuleMap x.val := (rfl)

/-- Composition of coefficient maps on a fixed lattice. -/
theorem powerSeriesLatticeMap_comp {U : Type*} [AddCommGroup U] [Module R U]
    (g : W →ₗ[R] U) (a : ℤ) :
    powerSeriesLatticeMap (g.comp f) a =
      (powerSeriesLatticeMap g a).comp (powerSeriesLatticeMap f a) := by
  ext x : 1
  apply Subtype.ext
  simp [LinearMap.hahnModuleMap_comp]

@[simp]
theorem powerSeriesLatticeMap_id (a : ℤ) :
    powerSeriesLatticeMap (LinearMap.id : V →ₗ[R] V) a = LinearMap.id := by
  ext x : 1
  apply Subtype.ext
  simp

end LinearMap

namespace HahnModule

section Topology

open Filter Topology TauCeti.HahnModule
open scoped PowerSeries.WithPiTopology

variable {R : Type*} [Ring R]

/-- Over a discrete ring, `R⟦X⟧` with its `X`-adic topology is an open topological subspace of the
Laurent series. -/
theorem isOpenEmbedding_of_coe_powerSeries [TopologicalSpace R] [DiscreteTopology R] :
    IsOpenEmbedding fun p : R⟦X⟧ ↦ of R (p : R⸨X⸩) := by
  let F : R⟦X⟧ →+ HahnModule ℤ R R :=
    (ofLinearEquiv R).toLinearMap.toAddMonoidHom.comp (HahnSeries.ofPowerSeries ℤ R).toAddMonoidHom
  have hcoe : ⇑F = fun p : R⟦X⟧ ↦ of R (p : R⸨X⸩) := funext fun p ↦ by simp [F]
  have hF (p : R⟦X⟧) (n : ℕ) : F p ∈ lattice R R n ↔ ∀ i < n, PowerSeries.coeff i p = 0 := by
    rw [hcoe, of_mem_lattice_iff, TauCeti.LaurentSeries.mem_lattice_iff_exists,
      ← PowerSeries.X_pow_dvd_iff]
    simp only [← HahnSeries.ofPowerSeries_X_pow, ← map_mul,
      HahnSeries.ofPowerSeries_injective.eq_iff, dvd_def, eq_comm]
  have hinj : Function.Injective F :=
    hcoe ▸ (of R).injective.comp HahnSeries.ofPowerSeries_injective
  have hrange : Set.range (fun p : R⟦X⟧ ↦ of R (p : R⸨X⸩)) = lattice R R 0 := by
    ext f
    simp [← of_symm_mem_lattice_iff, TauCeti.LaurentSeries.mem_lattice_zero_iff,
      Equiv.eq_symm_apply]
  refine ⟨?_, hrange ▸ isOpen_lattice R R 0⟩
  rw [← hcoe]
  refine ⟨IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr (le_antisymm ?_ ?_), hinj⟩
  · refine ((hasBasis_nhds_zero_lattice R R).comap F).ge_iff.mpr fun a _ ↦ ?_
    have h : ∀ᶠ p in 𝓝 (0 : R⟦X⟧), ∀ i < a.toNat, PowerSeries.coeff i p = 0 :=
      (Set.finite_Iio a.toNat).eventually_all.mpr fun i _ ↦
        (PowerSeries.WithPiTopology.continuous_coeff R i).tendsto' 0 0 (map_zero _)
          ((isOpen_discrete {0}).mem_nhds rfl)
    filter_upwards [h] with p hp
    exact lattice_antitone R R a.self_le_toNat ((hF p _).mpr hp)
  · refine tendsto_id'.mp
      ((PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto R _ _ _).mpr fun n ↦ ?_)
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [preimage_mem_comap (lattice_mem_nhds_zero R R (n + 1 : ℕ))] with p hp
    simpa using (hF p _).mp hp n n.lt_succ_self

/-- Over a discrete ring, the restriction of a continuous action of `R⸨X⸩` to `R⟦X⟧` is
continuous. The topology on `R⸨X⸩` is that of `HahnModule ℤ R R`. -/
theorem _root_.Continuous.continuousSMul_compHom_ofPowerSeries {M : Type*}
    [TopologicalSpace M] [MulAction R⸨X⸩ M] [TopologicalSpace R] [DiscreteTopology R]
    (hc : Continuous fun p : HahnModule ℤ R R × M ↦ (of R).symm p.1 • p.2) :
    letI := MulAction.compHom M (HahnSeries.ofPowerSeries ℤ R).toMonoidHom
    ContinuousSMul R⟦X⟧ M :=
  letI := MulAction.compHom M (HahnSeries.ofPowerSeries ℤ R).toMonoidHom
  ⟨(hc.comp (isOpenEmbedding_of_coe_powerSeries.continuous.prodMap continuous_id)).congr fun p ↦ by
    simp [MulAction.compHom_smul_def]⟩

/-- In a jointly continuous action of `R⸨X⸩` on a topological space, each Laurent series acts
continuously. The topology on `R⸨X⸩` is that of `HahnModule ℤ R R`. -/
theorem _root_.Continuous.continuousConstSMul_laurentSeries {M : Type*} [TopologicalSpace M]
    [SMul R⸨X⸩ M] (hc : Continuous fun p : HahnModule ℤ R R × M ↦ (of R).symm p.1 • p.2) :
    ContinuousConstSMul R⸨X⸩ M :=
  ⟨fun f ↦ (hc.comp (.prodMk_right (of R f))).congr fun _ ↦ by simp⟩

/-- **An open mapping criterion for module-valued Laurent series.** A continuous `R⸨X⸩`-linear map
from `V((t))` to a Hausdorff topological group on which each Laurent series acts continuously is
open if the closure of the image of a single lattice is a neighbourhood of zero. -/
theorem _root_.LinearMap.isOpenMap_of_closure_image_lattice_mem_nhds {V M : Type*} [AddCommGroup V]
    [Module R V] [AddCommGroup M] [Module R⸨X⸩ M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [T2Space M] [ContinuousConstSMul R⸨X⸩ M] (p : HahnModule ℤ R V →ₗ[R⸨X⸩] M) (hp : Continuous p)
    {b : ℤ} (h : closure (p '' lattice R V b) ∈ 𝓝 0) : IsOpenMap p := by
  refine TauCeti.isOpenMap_of_closure_image_mem_nhds p hp.continuousAt fun W hW ↦ ?_
  obtain ⟨a, -, ha⟩ := (hasBasis_nhds_zero_lattice R V).mem_iff.mp hW
  -- Multiplication by `Xᵃ⁻ᵇ` moves the given neighbourhood into the closure of `p (tᵃ V⟦t⟧)`.
  let u : R⸨X⸩ˣ := TauCeti.LaurentSeries.unitX ^ (a - b)
  have hu : u • closure (p '' lattice R V b) ∈ 𝓝 0 := by simpa using smul_mem_nhds_smul u h
  refine mem_of_superset hu ?_
  rintro _ ⟨x, hx, rfl⟩
  refine map_mem_closure (continuous_const_smul u) hx ?_
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨(HahnSeries.single (a - b) 1 : R⸨X⸩) • y, ha ?_, by simp [u]⟩
  simpa using (single_smul_mem_lattice_iff (a - b) b y).mpr hy

end Topology

end HahnModule

/-- A continuous `R`-linear map to a Hausdorff module which commutes with multiplication by `X` is
`R⸨X⸩`-linear, if the actions of `R⸨X⸩` on the two modules are continuous in the Laurent series. -/
theorem ContinuousLinearMap.map_laurentSeries_smul {R M N : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [Module R⸨X⸩ M] [IsScalarTower R R⸨X⸩ M] [TopologicalSpace M] [AddCommGroup N]
    [Module R N] [Module R⸨X⸩ N] [IsScalarTower R R⸨X⸩ N] [TopologicalSpace N] [T2Space N]
    (g : M →L[R] N)
    (hM : ∀ m : M, Continuous fun f : HahnModule ℤ R R ↦ (HahnModule.of R).symm f • m)
    (hN : ∀ x : N, Continuous fun f : HahnModule ℤ R R ↦ (HahnModule.of R).symm f • x)
    (hg : ∀ m, g ((HahnSeries.single 1 1 : R⸨X⸩) • m) = (HahnSeries.single 1 1 : R⸨X⸩) • g m)
    (f : R⸨X⸩) (m : M) : g (f • m) = f • g m := by
  -- Both sides are continuous in `f`, so it suffices to treat the monomials.
  let u : R⸨X⸩ˣ := TauCeti.LaurentSeries.unitX
  have hu (m : M) : g (u • m) = u • g m := by simpa [u, Units.smul_def] using hg m
  let φ : HahnModule ℤ R R →L[R] N :=
    { toLinearMap := g.toLinearMap ∘ₗ (LinearMap.toSpanSingleton R⸨X⸩ M m).restrictScalars R ∘ₗ
        (HahnModule.ofLinearEquiv R).symm.toLinearMap
      cont := (g.continuous.comp (hM m)).congr fun x ↦ by simp }
  let ψ : HahnModule ℤ R R →L[R] N :=
    { toLinearMap := (LinearMap.toSpanSingleton R⸨X⸩ N (g m)).restrictScalars R ∘ₗ
        (HahnModule.ofLinearEquiv R).symm.toLinearMap
      cont := (hN (g m)).congr fun x ↦ by simp }
  suffices φ = ψ by simpa [φ, ψ] using congr($this (HahnModule.of R f))
  refine TauCeti.HahnModule.continuousLinearMap_ext_single fun n a ↦ ?_
  have ha : (HahnSeries.single n a : R⸨X⸩) = a • ((u ^ n : R⸨X⸩ˣ) : R⸨X⸩) := by
    ext k
    simp [u, HahnSeries.coeff_single]
  have := TauCeti.apply_zpow_smul hu n m
  simp only [Units.smul_def] at this
  simp [φ, ψ, ha, this]
