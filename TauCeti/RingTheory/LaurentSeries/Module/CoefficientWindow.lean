/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Module.Lattice
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import TauCeti.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.Isomorphisms
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Flags of finite Laurent coefficient windows

The native lattice quotient `latticeQuotient R V a b` records the coefficients in `[a,b)`.
Decreasing the upper bound gives a quotient map; decreasing the lower bound gives an
inclusion. These are the maps induced by the quotient and inclusion of Laurent-series
lattices, respectively. They commute with multiplication by `X`.

Cutting an interval at an intermediate exponent splits its underlying coefficient module
into two windows. The resulting splittings are coefficient-linear; they need not respect
multiplication by `X`. This distinction matters when imposing stability conditions on
submodules of successively larger windows.

All scalar extension comparisons use finite coefficient products, so apply to arbitrary
coefficient algebras. The coefficient-ring action is the native coefficientwise Hahn-module
action, and power series act by convolution. No Laurent-series algebra instance is used.

The map `LinearMap.latticeQuotientMap` changes the coefficient module on a finite window.
The jets `latticeJet` commute with projections and coefficient maps. The window comparison
`latticeQuotientBaseChange` is compatible with successive extensions of the coefficient ring.
-/

public section

open scoped LaurentSeries PowerSeries TensorProduct

namespace TauCeti.HahnModule

open _root_.HahnModule

section Maps

variable (R V : Type*) [Ring R] [AddCommGroup V] [Module R V]
variable {a a' b b' c : ℤ}

/-- Drop the coefficients at and above `b` from the window `[a,b')`. -/
noncomputable def latticeQuotientProjection (a : ℤ) (h : b ≤ b') :
    latticeQuotient R V a b' →ₗ[R] latticeQuotient R V a b :=
  Submodule.factor (Submodule.comap_mono (lattice_antitone R V h))

/-- The projection is the quotient map on representatives in the same Laurent lattice. -/
@[simp]
theorem latticeQuotientProjection_mk (h : b ≤ b') (f : lattice R V a) :
    latticeQuotientProjection R V a h (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk f :=
  Submodule.factor_mk (Submodule.comap_mono (lattice_antitone R V h)) f

/-- Include `[a,b)` in `[a',b)` by its Laurent-series lattice inclusion. -/
noncomputable def latticeQuotientInclusion (h : a' ≤ a) (b : ℤ) :
    latticeQuotient R V a b →ₗ[R] latticeQuotient R V a' b :=
  Submodule.mapQ _ _ (Submodule.inclusion (lattice_antitone R V h))
    (by
      intro f hf
      simpa only [Submodule.mem_comap, Submodule.subtype_apply,
        Submodule.coe_inclusion] using hf)

/-- The inclusion is induced by the inclusion of Laurent-series lattices. -/
@[simp]
theorem latticeQuotientInclusion_mk (h : a' ≤ a) (f : lattice R V a) :
    latticeQuotientInclusion R V h b (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk ⟨f.val, lattice_antitone R V h f.property⟩ :=
  Submodule.mapQ_apply _ _ _ f

/-- In coefficient coordinates the projection is restriction. -/
@[simp]
theorem latticeQuotientEquiv_projection (h : b ≤ b') (q : latticeQuotient R V a b')
    (k : Finset.Ico a b) :
    latticeQuotientEquiv R V a b (latticeQuotientProjection R V a h q) k =
      latticeQuotientEquiv R V a b' q
        ⟨k, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp k.property).1,
          lt_of_lt_of_le (Finset.mem_Ico.mp k.property).2 h⟩⟩ := by
  induction q using Submodule.Quotient.induction_on with
  | _ f => simp

/-- In coefficient coordinates the inclusion extends by zero below its source bound. -/
@[simp]
theorem latticeQuotientEquiv_inclusion (h : a' ≤ a) (q : latticeQuotient R V a b)
    (k : Finset.Ico a' b) :
    latticeQuotientEquiv R V a' b (latticeQuotientInclusion R V h b q) k =
      if hk : a ≤ (k : ℤ) then
        latticeQuotientEquiv R V a b q
          ⟨k, Finset.mem_Ico.mpr ⟨hk, (Finset.mem_Ico.mp k.property).2⟩⟩
      else 0 := by
  induction q using Submodule.Quotient.induction_on with
  | _ f =>
    simp only [latticeQuotientInclusion_mk, latticeQuotientEquiv_mk]
    split_ifs with hk
    · rfl
    · exact (mem_lattice_iff R V).mp f.property k (by omega)

/-- Successive upper cuts compose to the direct upper cut. -/
@[simp]
theorem latticeQuotientProjection_comp (h : b ≤ b') (h' : b' ≤ c) :
    (latticeQuotientProjection R V a h).comp (latticeQuotientProjection R V a h') =
      latticeQuotientProjection R V a (h.trans h') := by
  unfold latticeQuotientProjection
  exact Submodule.factor_comp _ _

/-- Successive lower extensions compose to the direct lower extension. -/
@[simp]
theorem latticeQuotientInclusion_comp (h : a' ≤ a) (h' : a ≤ b) :
    (latticeQuotientInclusion R V h c).comp (latticeQuotientInclusion R V h' c) =
      latticeQuotientInclusion R V (h.trans h') c := by
  apply Submodule.quot_hom_ext
  intro f
  simp

/-- Changing the lower and upper bounds in either order gives the same map. -/
theorem latticeQuotientProjection_comp_inclusion (ha : a' ≤ a) (hb : b ≤ b') :
    (latticeQuotientProjection R V a' hb).comp (latticeQuotientInclusion R V ha b') =
      (latticeQuotientInclusion R V ha b).comp (latticeQuotientProjection R V a hb) := by
  apply Submodule.quot_hom_ext
  intro f
  simp only [LinearMap.comp_apply, latticeQuotientProjection_mk, latticeQuotientInclusion_mk]

/-- Cutting at the existing upper bound is the identity. -/
@[simp]
theorem latticeQuotientProjection_refl :
    latticeQuotientProjection R V a (le_refl b) = LinearMap.id := by
  unfold latticeQuotientProjection Submodule.factor
  exact Submodule.mapQ_id _ _

/-- Extending to the existing lower bound is the identity. -/
@[simp]
theorem latticeQuotientInclusion_refl :
    latticeQuotientInclusion R V (le_refl a) b = LinearMap.id := by
  apply Submodule.quot_hom_ext
  intro f
  simp

end Maps

section Splitting

variable (R V : Type*) [Ring R] [AddCommGroup V] [Module R V]
variable {a b c : ℤ}

/-- Split a finite Laurent window into its bottom and top coefficient windows.
This equivalence is coefficient-linear and need not commute with multiplication by `X`. -/
noncomputable def latticeQuotientSplit (hab : a ≤ b) (hbc : b ≤ c) :
    latticeQuotient R V a c ≃ₗ[R]
      latticeQuotient R V a b × latticeQuotient R V b c :=
  (latticeQuotientEquiv R V a c).trans ((LinearEquiv.piIcoSplit R V hab hbc).trans
    ((latticeQuotientEquiv R V a b).symm.prodCongr
      (latticeQuotientEquiv R V b c).symm))

/-- The bottom component of the splitting is the native upper projection. -/
@[simp]
theorem latticeQuotientSplit_fst (hab : a ≤ b) (hbc : b ≤ c)
    (q : latticeQuotient R V a c) :
    (latticeQuotientSplit R V hab hbc q).1 = latticeQuotientProjection R V a hbc q := by
  apply (latticeQuotientEquiv R V a b).injective
  ext k
  simp [latticeQuotientSplit]

/-- In coefficient coordinates the top component restricts to the upper interval. -/
@[simp]
theorem latticeQuotientEquiv_split_snd (hab : a ≤ b) (hbc : b ≤ c)
    (q : latticeQuotient R V a c) (k : Finset.Ico b c) :
    latticeQuotientEquiv R V b c (latticeQuotientSplit R V hab hbc q).2 k =
      latticeQuotientEquiv R V a c q
        ⟨k, Finset.mem_Ico.mpr
          ⟨hab.trans (Finset.mem_Ico.mp k.property).1, (Finset.mem_Ico.mp k.property).2⟩⟩ := by
  simp [latticeQuotientSplit]

/-- The upper-window inclusion is the second summand of the splitting. -/
@[simp]
theorem latticeQuotientSplit_inclusion (hab : a ≤ b) (hbc : b ≤ c)
    (q : latticeQuotient R V b c) :
    latticeQuotientSplit R V hab hbc (latticeQuotientInclusion R V hab c q) = (0, q) := by
  apply Prod.ext
  · apply (latticeQuotientEquiv R V a b).injective
    ext k
    simp [latticeQuotientSplit_fst, not_le.mpr (Finset.mem_Ico.mp k.property).2]
  · apply (latticeQuotientEquiv R V b c).injective
    ext k
    simp [(Finset.mem_Ico.mp k.property).1]

/-- The lower extension is injective, including when its source window is empty. -/
theorem latticeQuotientInclusion_injective (h : a ≤ b) (c : ℤ) :
    Function.Injective (latticeQuotientInclusion R V h c) := by
  rw [← LinearMap.ker_eq_bot]
  unfold latticeQuotientInclusion
  rw [Submodule.ker_mapQ]
  have hcomap :
      ((lattice R V c).comap (lattice R V a).subtype).comap
          (Submodule.inclusion (lattice_antitone R V h)) =
        (lattice R V c).comap (lattice R V b).subtype := by
    ext f
    simp only [Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_inclusion]
  rw [hcomap, Submodule.mkQ_map_self]

/-- Every upper projection is surjective. -/
theorem latticeQuotientProjection_surjective (a : ℤ) (h : b ≤ c) :
    Function.Surjective (latticeQuotientProjection R V a h) :=
  Submodule.factor_surjective (Submodule.comap_mono (lattice_antitone R V h))

/-- The kernel of the upper projection is exactly the upper-window inclusion. -/
theorem ker_latticeQuotientProjection (hab : a ≤ b) (hbc : b ≤ c) :
    LinearMap.ker (latticeQuotientProjection R V a hbc) =
      LinearMap.range (latticeQuotientInclusion R V hab c) := by
  unfold latticeQuotientProjection latticeQuotientInclusion Submodule.factor
  rw [Submodule.ker_mapQ, Submodule.range_mapQ, Submodule.range_inclusion,
    Submodule.comap_id]

/-- The top window identifies with the actual kernel of the upper projection. -/
noncomputable def latticeQuotientProjectionKerEquiv (hab : a ≤ b) (hbc : b ≤ c) :
    LinearMap.ker (latticeQuotientProjection R V a hbc) ≃ₗ[R] latticeQuotient R V b c :=
  (LinearEquiv.ofEq _ _ (ker_latticeQuotientProjection R V hab hbc)).trans
    (LinearEquiv.ofInjective (latticeQuotientInclusion R V hab c)
      (latticeQuotientInclusion_injective R V hab c)).symm

/-- The cokernel of the top-window inclusion is the bottom window. -/
noncomputable def latticeQuotientInclusionCokerEquiv (hab : a ≤ b) (hbc : b ≤ c) :
    (latticeQuotient R V a c ⧸ LinearMap.range (latticeQuotientInclusion R V hab c)) ≃ₗ[R]
      latticeQuotient R V a b :=
  (Submodule.quotEquivOfEq _ _ (by
    rw [← ker_latticeQuotientProjection R V hab hbc]
    unfold latticeQuotientProjection Submodule.factor
    rw [Submodule.ker_mapQ, Submodule.comap_id])).trans
      (Submodule.quotientQuotientEquivQuotient _ _
        (Submodule.comap_mono (lattice_antitone R V hbc)))

/-- The inverse splitting concatenates the two coefficient vectors. In particular, setting the
second component to zero gives a coefficient-linear section of the upper projection, and setting
the first to zero gives the lower inclusion (`latticeQuotientSplit_inclusion`). -/
@[simp]
theorem latticeQuotientEquiv_split_symm (hab : a ≤ b) (hbc : b ≤ c)
    (q : latticeQuotient R V a b) (r : latticeQuotient R V b c) (k : Finset.Ico a c) :
    latticeQuotientEquiv R V a c ((latticeQuotientSplit R V hab hbc).symm (q, r)) k =
      if hk : (k : ℤ) < b then
        latticeQuotientEquiv R V a b q
          ⟨k, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp k.property).1, hk⟩⟩
      else latticeQuotientEquiv R V b c r
        ⟨k, Finset.mem_Ico.mpr ⟨by omega, (Finset.mem_Ico.mp k.property).2⟩⟩ := by
  simp [latticeQuotientSplit]

/-- On quotient classes the cokernel comparison is the native upper projection. -/
@[simp]
theorem latticeQuotientInclusionCokerEquiv_mk (hab : a ≤ b) (hbc : b ≤ c)
    (q : latticeQuotient R V a c) :
    latticeQuotientInclusionCokerEquiv R V hab hbc (Submodule.Quotient.mk q) =
      latticeQuotientProjection R V a hbc q := by
  simp [latticeQuotientInclusionCokerEquiv, latticeQuotientProjection]

/-- The inverse cokernel comparison is the class of the coefficient-linear section of the upper
projection. -/
@[simp]
theorem latticeQuotientInclusionCokerEquiv_symm (hab : a ≤ b) (hbc : b ≤ c)
    (q : latticeQuotient R V a b) :
    (latticeQuotientInclusionCokerEquiv R V hab hbc).symm q =
      Submodule.Quotient.mk ((latticeQuotientSplit R V hab hbc).symm (q, 0)) := by
  apply (latticeQuotientInclusionCokerEquiv R V hab hbc).injective
  rw [LinearEquiv.apply_symm_apply, latticeQuotientInclusionCokerEquiv_mk,
    ← latticeQuotientSplit_fst R V hab, LinearEquiv.apply_symm_apply]

/-- The inverse kernel comparison is the native inclusion on its underlying element. -/
@[simp]
theorem latticeQuotientProjectionKerEquiv_symm_coe (hab : a ≤ b) (hbc : b ≤ c)
    (q : latticeQuotient R V b c) :
    ((latticeQuotientProjectionKerEquiv R V hab hbc).symm q : latticeQuotient R V a c) =
      latticeQuotientInclusion R V hab c q := by
  simp [latticeQuotientProjectionKerEquiv]

/-- The top component gives the kernel comparison without choosing a representative. -/
@[simp]
theorem latticeQuotientProjectionKerEquiv_apply (hab : a ≤ b) (hbc : b ≤ c)
    (q : LinearMap.ker (latticeQuotientProjection R V a hbc)) :
    latticeQuotientProjectionKerEquiv R V hab hbc q =
      (latticeQuotientSplit R V hab hbc q.val).2 := by
  obtain ⟨x, rfl⟩ := (latticeQuotientProjectionKerEquiv R V hab hbc).symm.surjective q
  simp

end Splitting

section Boundary

variable (R V : Type*) [Ring R] [AddCommGroup V] [Module R V]
variable {a b c : ℤ}

/-- The one-degree kernel of an upper projection is the coefficient module. -/
noncomputable def latticeQuotientProjectionKerSingleEquiv (hab : a ≤ b) :
    LinearMap.ker (latticeQuotientProjection R V a (by omega : b ≤ b + 1)) ≃ₗ[R] V :=
  (latticeQuotientProjectionKerEquiv R V hab (by omega : b ≤ b + 1)).trans
    (latticeQuotientSingleEquiv R V b)

/-- The one-degree kernel comparison reads its top coefficient. -/
@[simp]
theorem latticeQuotientProjectionKerSingleEquiv_apply (hab : a ≤ b)
    (q : LinearMap.ker (latticeQuotientProjection R V a (by omega : b ≤ b + 1))) :
    latticeQuotientProjectionKerSingleEquiv R V hab q =
      latticeQuotientEquiv R V a (b + 1) q.val
        ⟨b, Finset.mem_Ico.mpr ⟨hab, by omega⟩⟩ := by
  simp [latticeQuotientProjectionKerSingleEquiv]

/-- The inverse one-degree kernel comparison inserts the monomial at the top degree. -/
@[simp]
theorem latticeQuotientProjectionKerSingleEquiv_symm_coe (hab : a ≤ b) (v : V) :
    ((latticeQuotientProjectionKerSingleEquiv R V hab).symm v :
      latticeQuotient R V a (b + 1)) =
      Submodule.Quotient.mk ⟨of R (HahnSeries.single b v),
        of_single_mem_lattice R V hab v⟩ := by
  simp [latticeQuotientProjectionKerSingleEquiv]

/-- The cokernel of a lower inclusion across one degree is the coefficient module. -/
noncomputable def latticeQuotientInclusionCokerSingleEquiv (hab : a + 1 = b) (hbc : b ≤ c) :
    (latticeQuotient R V a c ⧸ LinearMap.range
      (latticeQuotientInclusion R V (by omega : a ≤ b) c)) ≃ₗ[R] V := by
  subst b
  exact (latticeQuotientInclusionCokerEquiv R V (by omega : a ≤ a + 1) hbc).trans
    (latticeQuotientSingleEquiv R V a)

/-- The one-degree cokernel comparison reads the bottom coefficient of a representative. -/
@[simp]
theorem latticeQuotientInclusionCokerSingleEquiv_mk (hab : a + 1 = b) (hbc : b ≤ c)
    (q : latticeQuotient R V a c) :
    latticeQuotientInclusionCokerSingleEquiv R V hab hbc (Submodule.Quotient.mk q) =
      latticeQuotientEquiv R V a c q ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩ := by
  subst b
  simp [latticeQuotientInclusionCokerSingleEquiv]

/-- The inverse one-degree cokernel comparison inserts the bottom monomial. -/
@[simp]
theorem latticeQuotientInclusionCokerSingleEquiv_symm (hab : a + 1 = b) (hbc : b ≤ c) (v : V) :
    (latticeQuotientInclusionCokerSingleEquiv R V hab hbc).symm v =
      Submodule.Quotient.mk (Submodule.Quotient.mk
        ⟨of R (HahnSeries.single a v), of_single_mem_lattice R V le_rfl v⟩) := by
  apply (latticeQuotientInclusionCokerSingleEquiv R V hab hbc).injective
  simp

end Boundary

section Shift

variable (R V : Type*) [Ring R] [AddCommGroup V] [Module R V]
variable {a a' b b' : ℤ}

/-- Upper projections commute with the inherited action of every power series. -/
@[simp]
theorem latticeQuotientProjection_smul (h : b ≤ b') (p : R⟦X⟧)
    (q : latticeQuotient R V a b') :
    latticeQuotientProjection R V a h (p • q) =
      p • latticeQuotientProjection R V a h q := by
  induction q using Submodule.Quotient.induction_on with
  | _ f => simp only [smul_latticeQuotient_mk, latticeQuotientProjection_mk]

/-- Lower inclusions commute with the inherited action of every power series. -/
@[simp]
theorem latticeQuotientInclusion_smul (h : a' ≤ a) (p : R⟦X⟧)
    (q : latticeQuotient R V a b) :
    latticeQuotientInclusion R V h b (p • q) =
      p • latticeQuotientInclusion R V h b q := by
  induction q using Submodule.Quotient.induction_on with
  | _ f => simp

/-- Upper projections intertwine truncated multiplication by `X`. -/
theorem latticeQuotientProjection_shift (h : b ≤ b') (q : latticeQuotient R V a b') :
    latticeQuotientProjection R V a h (latticeQuotientShift R V a b' q) =
      latticeQuotientShift R V a b (latticeQuotientProjection R V a h q) := by
  simp only [latticeQuotientShift_apply, latticeQuotientProjection_smul]

/-- Lower inclusions intertwine truncated multiplication by `X`. -/
theorem latticeQuotientInclusion_shift (h : a' ≤ a) (q : latticeQuotient R V a b) :
    latticeQuotientInclusion R V h b (latticeQuotientShift R V a b q) =
      latticeQuotientShift R V a' b (latticeQuotientInclusion R V h b q) := by
  simp only [latticeQuotientShift_apply, latticeQuotientInclusion_smul]

/-- The upper projection commutes with the shift as a composition of linear maps. -/
theorem latticeQuotientProjection_comp_shift (h : b ≤ b') :
    (latticeQuotientProjection R V a h).comp (latticeQuotientShift R V a b') =
      (latticeQuotientShift R V a b).comp (latticeQuotientProjection R V a h) := by
  apply LinearMap.ext
  intro q
  exact latticeQuotientProjection_shift R V h q

/-- The lower inclusion commutes with the shift as a composition of linear maps. -/
theorem latticeQuotientInclusion_comp_shift (h : a' ≤ a) :
    (latticeQuotientInclusion R V h b).comp (latticeQuotientShift R V a b) =
      (latticeQuotientShift R V a' b).comp (latticeQuotientInclusion R V h b) := by
  apply LinearMap.ext
  intro q
  exact latticeQuotientInclusion_shift R V h q

/-- The top one-degree kernel is annihilated by the ambient truncated shift. -/
theorem latticeQuotientShift_eq_zero_of_mem_ker
    (q : latticeQuotient R V a (b + 1))
    (hq : q ∈ LinearMap.ker (latticeQuotientProjection R V a (by omega : b ≤ b + 1))) :
    latticeQuotientShift R V a (b + 1) q = 0 := by
  by_cases hab : a ≤ b
  · rw [ker_latticeQuotientProjection R V hab (by omega)] at hq
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hq
    rw [← latticeQuotientInclusion_shift, latticeQuotientShift_add_one_eq_zero]
    simp
  · rw [latticeQuotientShift_eq_zero_of_le R V (by omega), LinearMap.zero_apply]

/-- The bottom one-degree cokernel has zero induced shift. -/
@[simp]
theorem mk_latticeQuotientShift_eq_zero
    (q : latticeQuotient R V a b) :
    (Submodule.Quotient.mk (latticeQuotientShift R V a b q) :
      latticeQuotient R V a b ⧸
        LinearMap.range (latticeQuotientInclusion R V (by omega : a ≤ a + 1) b)) = 0 := by
  by_cases h : a + 1 ≤ b
  · apply (latticeQuotientInclusionCokerEquiv R V (by omega : a ≤ a + 1) h).injective
    rw [latticeQuotientInclusionCokerEquiv_mk, latticeQuotientProjection_shift,
      latticeQuotientShift_add_one_eq_zero]
    simp
  · simp [latticeQuotientShift_eq_zero_of_le R V (by omega : b ≤ a + 1)]

end Shift

end TauCeti.HahnModule

namespace LinearMap

open TauCeti.HahnModule

variable {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] (f : V →ₗ[R] W)

/-- Apply a coefficient map to the finite window `[a,b)`. -/
noncomputable def latticeQuotientMap (a b : ℤ) :
    latticeQuotient R V a b →ₗ[R] latticeQuotient R W a b :=
  Submodule.mapQ _ _ (f.hahnModuleMap.toLinearMap.restrict
    (fun _ hx ↦ f.hahnModuleMap_mem_lattice hx)) (fun _ hx ↦ f.hahnModuleMap_mem_lattice hx)

@[simp]
theorem latticeQuotientMap_mk (a b : ℤ) (x : lattice R V a) :
    latticeQuotientMap f a b (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨f.hahnModuleMap x.val, f.hahnModuleMap_mem_lattice x.property⟩ :
        lattice R W a) := by
  exact Submodule.mapQ_apply _ _ _ x

/-- Coefficient maps on a finite window commute with multiplication by power series. -/
@[simp]
theorem latticeQuotientMap_smul (a b : ℤ) (p : R⟦X⟧) (x : latticeQuotient R V a b) :
    latticeQuotientMap f a b (p • x) = p • latticeQuotientMap f a b x := by
  induction x using Submodule.Quotient.induction_on with
  | _ y =>
    rw [smul_latticeQuotient_mk, latticeQuotientMap_mk, latticeQuotientMap_mk,
      smul_latticeQuotient_mk]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    exact f.hahnModuleMap_powerSeries_smul p y.val

@[simp]
theorem latticeQuotientEquiv_map (a b : ℤ) (x : latticeQuotient R V a b) (k : Finset.Ico a b) :
    latticeQuotientEquiv R W a b (latticeQuotientMap f a b x) k =
      f (latticeQuotientEquiv R V a b x k) := by
  induction x using Submodule.Quotient.induction_on with
  | _ y =>
    rw [latticeQuotientMap_mk, latticeQuotientEquiv_mk, latticeQuotientEquiv_mk,
      coeff_hahnModuleMap]

/-- The window coordinates identify the induced map with the product of coefficient maps. -/
theorem piMap_comp_latticeQuotientEquiv (a b : ℤ) :
    (LinearMap.piMap fun _ : Finset.Ico a b ↦ f).comp
      (latticeQuotientEquiv R V a b).toLinearMap =
    (latticeQuotientEquiv R W a b).toLinearMap.comp (latticeQuotientMap f a b) := by
  ext x k
  simp

@[simp]
theorem latticeQuotientMap_id (a b : ℤ) :
    latticeQuotientMap (LinearMap.id : V →ₗ[R] V) a b = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply (latticeQuotientEquiv R V a b).injective
  funext k
  simp

theorem latticeQuotientMap_comp {U : Type*} [AddCommGroup U] [Module R U]
    (g : U →ₗ[R] V) (a b : ℤ) :
    latticeQuotientMap (f.comp g) a b =
      (latticeQuotientMap f a b).comp (latticeQuotientMap g a b) := by
  apply LinearMap.ext
  intro x
  apply (latticeQuotientEquiv R W a b).injective
  funext k
  simp

theorem latticeQuotientProjection_map (a : ℤ) {b c : ℤ} (h : b ≤ c)
    (x : latticeQuotient R V a c) :
    latticeQuotientProjection R W a h (latticeQuotientMap f a c x) =
      latticeQuotientMap f a b (latticeQuotientProjection R V a h x) := by
  apply (latticeQuotientEquiv R W a b).injective
  funext k
  simp only [latticeQuotientEquiv_projection, latticeQuotientEquiv_map]

theorem latticeQuotientInclusion_map {a c : ℤ} (h : c ≤ a) (b : ℤ)
    (x : latticeQuotient R V a b) :
    latticeQuotientInclusion R W h b (latticeQuotientMap f a b x) =
      latticeQuotientMap f c b (latticeQuotientInclusion R V h b x) := by
  apply (latticeQuotientEquiv R W c b).injective
  funext k
  simp only [latticeQuotientEquiv_inclusion, latticeQuotientEquiv_map]
  split <;> simp

theorem latticeQuotientShift_map (a b : ℤ) (x : latticeQuotient R V a b) :
    latticeQuotientShift R W a b (latticeQuotientMap f a b x) =
      latticeQuotientMap f a b (latticeQuotientShift R V a b x) := by
  apply (latticeQuotientEquiv R W a b).injective
  funext k
  simp only [latticeQuotientEquiv_shift, latticeQuotientEquiv_map]
  split <;> simp

end LinearMap

open LinearMap
namespace TauCeti.HahnModule

open _root_.HahnModule

section Jets

variable (R V : Type*) [Ring R] [AddCommGroup V] [Module R V]

/-- The window of length `n` starting at `a` of an element of the lattice. -/
noncomputable def latticeJet (a : ℤ) (n : ℕ) :
    powerSeriesLattice R V a →ₗ[R⟦X⟧] latticeQuotient R V a (a + n) where
  toFun x := Submodule.Quotient.mk (⟨x.val,
    (mem_powerSeriesLattice R V).mp x.property⟩ : lattice R V a)
  map_add' _ _ := by rfl
  map_smul' p x := by
    rw [RingHom.id_apply, smul_latticeQuotient_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (Submodule.coe_smul p x))

/-- The finite window is represented by the same underlying Laurent series. -/
theorem latticeJet_apply (a : ℤ) (n : ℕ) (x : powerSeriesLattice R V a) :
    latticeJet R V a n x = Submodule.Quotient.mk (⟨x.val,
      (mem_powerSeriesLattice R V).mp x.property⟩ : lattice R V a) := by
  rfl

/-- Jet coordinates are the original Laurent coefficients in the window. -/
@[simp]
theorem latticeQuotientEquiv_latticeJet (a : ℤ) (n : ℕ) (x : powerSeriesLattice R V a)
    (k : Finset.Ico a (a + n)) :
    latticeQuotientEquiv R V a (a + n) (latticeJet R V a n x) k = ((of R).symm x.val).coeff k := by
  rw [latticeJet_apply, latticeQuotientEquiv_mk]

/-- Two series in a lattice give the same jet exactly when their difference belongs
to the lattice shifted by the length of the window. -/
theorem latticeJet_eq_iff_sub_mem (a : ℤ) (n : ℕ) (x y : powerSeriesLattice R V a) :
    latticeJet R V a n x = latticeJet R V a n y ↔
      x.val - y.val ∈ powerSeriesLattice R V (a + n) := by
  rw [mem_powerSeriesLattice, latticeJet_apply, latticeJet_apply, Submodule.Quotient.eq,
    Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub]

/-- Every finite window is represented by a series in the lattice. -/
theorem latticeJet_surjective (a : ℤ) (n : ℕ) :
    Function.Surjective (latticeJet R V a n) :=
  fun q ↦ by
    induction q using Submodule.Quotient.induction_on with
    | _ y => exact ⟨⟨y.val, (mem_powerSeriesLattice R V).mpr y.property⟩, rfl⟩

@[simp]
theorem latticeQuotientProjection_latticeJet (a : ℤ) {m n : ℕ} (h : a + m ≤ a + n)
    (x : powerSeriesLattice R V a) :
    latticeQuotientProjection R V a h (latticeJet R V a n x) = latticeJet R V a m x := by
  rw [latticeJet_apply, latticeJet_apply, latticeQuotientProjection_mk]

variable {R V}

/-- Passing to a jet commutes with coefficient maps. -/
theorem _root_.LinearMap.latticeJet_map {W : Type*} [AddCommGroup W] [Module R W] (f : V →ₗ[R] W)
    (a : ℤ) (n : ℕ) (x : powerSeriesLattice R V a) :
    latticeJet R W a n (latticeMap f a x) =
      latticeQuotientMap f a (a + n) (latticeJet R V a n x) := by
  apply (latticeQuotientEquiv R W a (a + n)).injective
  funext k
  rw [latticeQuotientEquiv_map, latticeQuotientEquiv_latticeJet,
    latticeQuotientEquiv_latticeJet]
  simp only [latticeMap_apply, LinearMap.coeff_hahnModuleMap]

end Jets


section BaseChange

variable (R V A : Type*) [CommRing R] [AddCommGroup V] [Module R V]
  [Ring A] [Algebra R A]

/-- Extension of coefficients on finite Laurent windows to an arbitrary, possibly
noncommutative, coefficient algebra. No flatness is required. -/
noncomputable def latticeQuotientBaseChange (a b : ℤ) :
    A ⊗[R] latticeQuotient R V a b ≃ₗ[A] latticeQuotient A (A ⊗[R] V) a b :=
  let f : A ⊗[R] latticeQuotient R V a b →ₗ[A] (Finset.Ico a b → A ⊗[R] V) :=
    LinearMap.pi fun k ↦
      ((LinearMap.proj k).comp (latticeQuotientEquiv R V a b).toLinearMap).baseChange A
  -- Mathlib's finite-product equivalence requires commutative scalars, so use `R` here.
  let e := (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R A)
    (latticeQuotientEquiv R V a b)).trans
      (TensorProduct.piRight R R A (fun _ : Finset.Ico a b ↦ V))
  have hf : ⇑f = ⇑e := by
    have heq : f.restrictScalars R = e.toLinearMap := by
      apply TensorProduct.ext'
      intro x q
      ext k
      simp [f, e]
    exact congrArg DFunLike.coe heq
  (LinearEquiv.ofBijective f (hf ▸ e.bijective)).trans
    (latticeQuotientEquiv A (A ⊗[R] V) a b).symm

/-- On a pure tensor the coefficient comparison tensors each coefficient separately. -/
@[simp]
theorem latticeQuotientEquiv_baseChange_tmul (a b : ℤ) (x : A)
    (q : latticeQuotient R V a b) (k : Finset.Ico a b) :
    latticeQuotientEquiv A (A ⊗[R] V) a b
      (latticeQuotientBaseChange R V A a b (x ⊗ₜ[R] q)) k =
        x ⊗ₜ[R] latticeQuotientEquiv R V a b q k := by
  simp [latticeQuotientBaseChange]

/-- Scalar extension commutes with upper projection, even along nonflat coefficient maps. -/
theorem latticeQuotientBaseChange_comp_projection {a b b' : ℤ} (h : b ≤ b') :
    (latticeQuotientBaseChange R V A a b).toLinearMap.comp
        ((latticeQuotientProjection R V a h).baseChange A) =
      (latticeQuotientProjection A (A ⊗[R] V) a h).comp
        (latticeQuotientBaseChange R V A a b').toLinearMap := by
  refine LinearMap.ext_one_tmul fun q ↦ ?_
  apply (latticeQuotientEquiv A (A ⊗[R] V) a b).injective
  ext k
  simp

/-- Scalar extension commutes with upper projection, even along nonflat coefficient maps. -/
theorem latticeQuotientBaseChange_projection {a b b' : ℤ} (h : b ≤ b')
    (q : A ⊗[R] latticeQuotient R V a b') :
    latticeQuotientBaseChange R V A a b
        ((latticeQuotientProjection R V a h).baseChange A q) =
      latticeQuotientProjection A (A ⊗[R] V) a h
        (latticeQuotientBaseChange R V A a b' q) :=
  LinearMap.congr_fun (latticeQuotientBaseChange_comp_projection R V A h) q

/-- Scalar extension commutes with lower inclusion, even along nonflat coefficient maps. -/
theorem latticeQuotientBaseChange_comp_inclusion {a a' b : ℤ} (h : a' ≤ a) :
    (latticeQuotientBaseChange R V A a' b).toLinearMap.comp
        ((latticeQuotientInclusion R V h b).baseChange A) =
      (latticeQuotientInclusion A (A ⊗[R] V) h b).comp
        (latticeQuotientBaseChange R V A a b).toLinearMap := by
  refine LinearMap.ext_one_tmul fun q ↦ ?_
  apply (latticeQuotientEquiv A (A ⊗[R] V) a' b).injective
  ext k
  by_cases hk : a ≤ (k : ℤ) <;> simp [hk]

/-- Scalar extension commutes with lower inclusion, even along nonflat coefficient maps. -/
theorem latticeQuotientBaseChange_inclusion {a a' b : ℤ} (h : a' ≤ a)
    (q : A ⊗[R] latticeQuotient R V a b) :
    latticeQuotientBaseChange R V A a' b
        ((latticeQuotientInclusion R V h b).baseChange A q) =
      latticeQuotientInclusion A (A ⊗[R] V) h b
        (latticeQuotientBaseChange R V A a b q) :=
  LinearMap.congr_fun (latticeQuotientBaseChange_comp_inclusion R V A h) q

/-- Scalar extension commutes with the truncated shift. -/
theorem latticeQuotientBaseChange_comp_shift (a b : ℤ) :
    (latticeQuotientBaseChange R V A a b).toLinearMap.comp
        ((latticeQuotientShift R V a b).baseChange A) =
      (latticeQuotientShift A (A ⊗[R] V) a b).comp
        (latticeQuotientBaseChange R V A a b).toLinearMap := by
  refine LinearMap.ext_one_tmul fun q ↦ ?_
  apply (latticeQuotientEquiv A (A ⊗[R] V) a b).injective
  ext k
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.baseChange_tmul,
    latticeQuotientEquiv_baseChange_tmul, latticeQuotientEquiv_shift]
  split_ifs <;> simp

/-- Scalar extension commutes with the truncated shift. -/
theorem latticeQuotientBaseChange_shift (a b : ℤ)
    (q : A ⊗[R] latticeQuotient R V a b) :
    latticeQuotientBaseChange R V A a b ((latticeQuotientShift R V a b).baseChange A q) =
      latticeQuotientShift A (A ⊗[R] V) a b (latticeQuotientBaseChange R V A a b q) :=
  LinearMap.congr_fun (latticeQuotientBaseChange_comp_shift R V A a b) q

/-- Scalar extension respects the splitting as an equality of linear maps. -/
theorem latticeQuotientBaseChange_comp_split {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    (latticeQuotientSplit A (A ⊗[R] V) hab hbc).toLinearMap.comp
        (latticeQuotientBaseChange R V A a c).toLinearMap =
      ((latticeQuotientBaseChange R V A a b).prodCongr
        (latticeQuotientBaseChange R V A b c)).toLinearMap.comp
          ((TensorProduct.prodRight R A A _ _).toLinearMap.comp
            ((latticeQuotientSplit R V hab hbc).toLinearMap.baseChange A)) := by
  refine LinearMap.ext_one_tmul fun q ↦ ?_
  apply Prod.ext
  · apply (latticeQuotientEquiv A (A ⊗[R] V) a b).injective
    ext k
    simp
  · apply (latticeQuotientEquiv A (A ⊗[R] V) b c).injective
    ext k
    simp

/-- Scalar extension respects the coefficient-linear splitting on arbitrary tensors. -/
theorem latticeQuotientBaseChange_split {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c)
    (z : A ⊗[R] latticeQuotient R V a c) :
    latticeQuotientSplit A (A ⊗[R] V) hab hbc (latticeQuotientBaseChange R V A a c z) =
      ((latticeQuotientBaseChange R V A a b).prodCongr
        (latticeQuotientBaseChange R V A b c))
          (TensorProduct.prodRight R A A _ _
            ((latticeQuotientSplit R V hab hbc).toLinearMap.baseChange A z)) :=
  LinearMap.congr_fun (latticeQuotientBaseChange_comp_split R V A hab hbc) z

/-- On pure tensors the splitting comparison tensors each summand separately. -/
theorem latticeQuotientBaseChange_split_tmul {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c)
    (x : A) (q : latticeQuotient R V a c) :
    latticeQuotientSplit A (A ⊗[R] V) hab hbc
        (latticeQuotientBaseChange R V A a c (x ⊗ₜ[R] q)) =
      (latticeQuotientBaseChange R V A a b
        (x ⊗ₜ[R] (latticeQuotientSplit R V hab hbc q).1),
      latticeQuotientBaseChange R V A b c
        (x ⊗ₜ[R] (latticeQuotientSplit R V hab hbc q).2)) := by
  simpa using latticeQuotientBaseChange_split R V A hab hbc (x ⊗ₜ[R] q)

variable {R V} {W : Type*} [AddCommGroup W] [Module R W]

/-- The window comparison is natural in the coefficient module. -/
theorem latticeQuotientBaseChange_comp_map (f : V →ₗ[R] W) (a b : ℤ) :
    (latticeQuotientBaseChange R W A a b).toLinearMap.comp
        ((latticeQuotientMap f a b).baseChange A) =
      (latticeQuotientMap (f.baseChange A) a b).comp
        (latticeQuotientBaseChange R V A a b).toLinearMap := by
  refine LinearMap.ext_one_tmul fun x ↦ ?_
  apply (latticeQuotientEquiv A (A ⊗[R] W) a b).injective
  funext k
  simp

/-- Extending a coefficient map on windows agrees with applying the extended map. -/
theorem latticeQuotientBaseChange_map (f : V →ₗ[R] W) (a b : ℤ)
    (x : A ⊗[R] latticeQuotient R V a b) :
    latticeQuotientBaseChange R W A a b ((latticeQuotientMap f a b).baseChange A x) =
      latticeQuotientMap (f.baseChange A) a b (latticeQuotientBaseChange R V A a b x) :=
  LinearMap.congr_fun (latticeQuotientBaseChange_comp_map A f a b) x

end BaseChange

section Tower

variable (R V A : Type*) [CommRing R] [AddCommGroup V] [Module R V]
  [CommRing A] [Algebra R A]

open TensorProduct.AlgebraTensorModule

variable (B : Type*) [Ring B] [Algebra A B] [Algebra R B] [IsScalarTower R A B]

/-- Comparing windows twice agrees with comparing them over the composite algebra. -/
theorem latticeQuotientBaseChange_trans (a b : ℤ)
    (x : B ⊗[A] (A ⊗[R] latticeQuotient R V a b)) :
    latticeQuotientMap (cancelBaseChange R A B B V).toLinearMap a b
      (latticeQuotientBaseChange A (A ⊗[R] V) B a b
        (((latticeQuotientBaseChange R V A a b).baseChange A B _ _) x)) =
    latticeQuotientBaseChange R V B a b (cancelBaseChange R A B B (latticeQuotient R V a b) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r y =>
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul s z =>
      apply (latticeQuotientEquiv B (B ⊗[R] V) a b).injective
      funext k
      simp only [latticeQuotientEquiv_map, LinearEquiv.baseChange_tmul,
        latticeQuotientEquiv_baseChange_tmul, LinearEquiv.coe_toLinearMap, cancelBaseChange_tmul]

end Tower

end TauCeti.HahnModule
