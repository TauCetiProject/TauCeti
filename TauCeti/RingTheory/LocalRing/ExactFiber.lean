/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Exactness over the residue field

For a complex of modules over a local ring whose last term is flat, exactness at
the middle term after tensoring with the residue field implies freeness of the incoming
cokernel. This applies to the degree preceding a vanishing fibre cohomology group.
-/

public section

open IsLocalRing TensorProduct

namespace LinearMap

variable {R A B C : Type*} [CommRing R] [IsLocalRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [Module.Finite R B] [Module.Flat R C]

/-- The cokernel of the first map in a complex of modules over a local ring is free if
tensoring the complex with the residue field makes it exact at the middle term, the middle
term is finite and the last term is flat. -/
theorem free_quotient_range_of_exact_lTensor_residueField (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hcomp : g.comp f = 0)
    (h : Function.Exact (f.lTensor (ResidueField R)) (g.lTensor (ResidueField R))) :
    Module.Free R (B ⧸ LinearMap.range f) := by
  let D := B ⧸ range f
  let q := (range f).mkQ
  let g' := (range f).liftQ g (range_le_ker_iff.mpr hcomp)
  let k := ResidueField R
  have hq := lTensor_surjective k (Submodule.mkQ_surjective (range f))
  have hg' : g'.comp q = g := (range f).liftQ_mkQ g _
  have hqf : q.comp f = 0 := by
    rw [← range_le_ker_iff, Submodule.ker_mkQ]
  have hinj : Function.Injective (g'.lTensor k) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨x, rfl⟩ := hq z
    have hx : (g.lTensor k) x = 0 := by
      rw [← hg', lTensor_comp, comp_apply]
      exact hz
    obtain ⟨y, rfl⟩ := (h x).mp hx
    rw [← comp_apply, ← lTensor_comp, hqf, lTensor_zero, LinearMap.zero_apply]
  let b := Module.Free.chooseBasis k (k ⊗[R] D)
  obtain ⟨v, hv⟩ := (TensorProduct.mk_surjective R D k Ideal.Quotient.mk_surjective).comp_left b
  have hv' : TensorProduct.mk R k C 1 ∘ (g' ∘ v) = g'.baseChange k ∘ b := by
    funext i
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, ← congr_fun hv i]
    simp
  have hli := Module.IsLocalRing.linearIndependent_of_flat (g' ∘ v)
    (hv'.symm ▸ b.linearIndependent.map' (g'.baseChange k) (LinearMap.ker_eq_bot.mpr hinj))
  exact Module.Free.of_basis (Module.Basis.mk (hli.of_comp g')
    (span_eq_top_of_tmul_eq_basis v b (congr_fun hv)).ge)

end LinearMap
