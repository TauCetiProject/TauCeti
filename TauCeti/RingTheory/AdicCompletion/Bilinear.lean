/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Extension
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Bilinear pairings on completed modules

Complete a bilinear pairing in both variables, with values in the completion of its target.
For comparisons into a derived complete module, identities between bilinear pairings can be
checked before either source is completed. This applies to products on cohomology even when
the cohomology groups need not be separated.
-/

public noncomputable section

open TauCeti

namespace AdicCompletion

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
  {I : Ideal R} (hI : I.FG)

include hI in
/-- A bilinear map to a derived complete target is determined on pairs of ordinary elements. -/
theorem bilinear_ext_of_isDerivedComplete (hP : IsDerivedComplete I P)
    {f g : AdicCompletion I M →ₗ[R] AdicCompletion I N →ₗ[R] P}
    (h : ∀ m n, f (of I M m) (of I N n) = g (of I M m) (of I N n)) : f = g := by
  have hP' : IsDerivedComplete (I.map (RingHom.id R)) P := by simpa using hP
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  have hx (m : M) : f (of I M m) = g (of I M m) :=
    semilinearMap_ext_of_isDerivedComplete hI hP' (h m)
  have hy : f.flip y = g.flip y :=
    semilinearMap_ext_of_isDerivedComplete hI hP' fun m ↦ LinearMap.congr_fun (hx m) y
  exact LinearMap.congr_fun hy x

/-- Completion of a pairing in both arguments. -/
@[expose] def mapBilinear (f : M →ₗ[R] N →ₗ[R] P) :
    AdicCompletion I M →ₗ[R] AdicCompletion I N →ₗ[R] AdicCompletion I P := by
  letI := AdicCompletion.isAdicComplete (M := P) hI
  let g : M →ₗ[R] AdicCompletion I N →ₗ[R] AdicCompletion I P :=
    { toFun x := (map I (f x)).restrictScalars R
      map_add' x y := by simp
      map_smul' r x := by ext; simp }
  let e := (ofLinearEquiv I (AdicCompletion I P)).symm.toLinearMap
  exact LinearMap.flip
    { toFun y := e ∘ₗ (map I (g.flip y)).restrictScalars R
      map_add' x y := by ext; simp
      map_smul' r x := by ext; simp }

@[simp] theorem mapBilinear_of (f : M →ₗ[R] N →ₗ[R] P) (x : M) (y : N) :
    mapBilinear hI f (of I M x) (of I N y) = of I P (f x y) := by
  let := AdicCompletion.isAdicComplete (M := P) hI
  change (ofLinearEquiv I (AdicCompletion I P)).symm
    (of I (AdicCompletion I P) (of I P (f x y))) = _
  rw [ofLinearEquiv_symm_of]

variable {X Y Z : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z]

/-- To compare the completed product against another pairing with derived complete target,
it suffices to compare the original product on ordinary elements. -/
theorem mapBilinear_comparison (hZ : IsDerivedComplete I Z)
    (f : M →ₗ[R] N →ₗ[R] P) (g : X →ₗ[R] Y →ₗ[R] Z)
    (a : AdicCompletion I M →ₗ[R] X) (b : AdicCompletion I N →ₗ[R] Y)
    (c : AdicCompletion I P →ₗ[R] Z)
    (h : ∀ m n, c (of I P (f m n)) = g (a (of I M m)) (b (of I N n)))
    (x : AdicCompletion I M) (y : AdicCompletion I N) :
    c (mapBilinear hI f x y) = g (a x) (b y) := by
  have he : (mapBilinear hI f).compr₂ c = g.compl₁₂ a b := by
    refine bilinear_ext_of_isDerivedComplete hI hZ fun m n ↦ ?_
    change c (mapBilinear hI f (of I M m) (of I N n)) = g (a (of I M m)) (b (of I N n))
    rw [mapBilinear_of, h]
  exact LinearMap.congr_fun (LinearMap.congr_fun he x) y

/-- Completed products are natural in maps of pairings. -/
theorem mapBilinear_naturality (f : M →ₗ[R] N →ₗ[R] P) (g : X →ₗ[R] Y →ₗ[R] Z)
    (a : M →ₗ[R] X) (b : N →ₗ[R] Y) (c : P →ₗ[R] Z)
    (h : ∀ m n, c (f m n) = g (a m) (b n))
    (x : AdicCompletion I M) (y : AdicCompletion I N) :
    map I c (mapBilinear hI f x y) = mapBilinear hI g (map I a x) (map I b y) := by
  let := AdicCompletion.isAdicComplete (M := Z) hI
  exact mapBilinear_comparison hI .of_isAdicComplete f (mapBilinear hI g)
    ((map I a).restrictScalars R) ((map I b).restrictScalars R) ((map I c).restrictScalars R)
    (fun m n ↦ by simp only [LinearMap.restrictScalars_apply, map_of, mapBilinear_of, h]) x y

end AdicCompletion
