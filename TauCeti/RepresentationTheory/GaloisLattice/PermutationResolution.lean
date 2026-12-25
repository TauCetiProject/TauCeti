/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisLattice.FiniteQuotient
public import TauCeti.RepresentationTheory.IsPermutation
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.OpenSubgroup
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.FinitelyGenerated
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Rep.Subrepresentation

/-!
# Permutation resolutions of Galois lattices

Let `k` be a field with absolute Galois group `Γ`. Every Galois lattice `A` over `k` is a quotient
of a permutation lattice, a finite direct sum of lattices `ℤ[Γ ⧸ U]` in which the subgroups `U`
contain the kernel of the action on `A` (`Representation.exists_surjective_of_finite_asModule`). The
kernel is again a Galois lattice, and `Γ` acts on the permutation lattice through the quotient by
which it acts on `A`. For the cocharacter lattice of a torus this is a resolution of the torus by an
induced torus whose kernel is a torus.

## Main results

* `TauCeti.GaloisLatticeCat.exists_isPermutation_exact`: the resolution.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220,
  proof of Lemma 2.2.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {k : Type u} [Field k]

namespace GaloisLatticeCat

/-- **Permutation resolutions of Galois lattices.** Every Galois lattice `M` lies in a short exact
sequence `0 → N → P → M → 0` of Galois lattices in which `P` is a permutation lattice, and an
element of the absolute Galois group that acts trivially on `M` also acts trivially on `P`. -/
theorem exists_isPermutation_exact (M : GaloisLatticeCat k) :
    ∃ (P N : GaloisLatticeCat k) (j : N ⟶ P) (f : P ⟶ M),
      P.obj.ρ.IsPermutation ∧ M.obj.ρ.ker ≤ P.obj.ρ.ker ∧ Function.Injective j.hom.hom ∧
        Function.Exact j.hom.hom f.hom.hom ∧ Function.Surjective f.hom.hom := by
  obtain ⟨n, U, hU, f₀, hsurj⟩ := Representation.exists_surjective_of_finite_asModule
    (ρ := M.obj.ρ) (P := fun U ↦ M.obj.ρ.ker ≤ U) fun v ↦ ⟨_, fun σ hσ ↦
      Representation.mem_stabilizer.2 (by rw [MonoidHom.mem_ker.1 hσ, one_apply_eq_self]), le_rfl⟩
  have hopen (i : Fin n) : IsOpen (U i : Set (Field.absoluteGaloisGroup k)) :=
    Subgroup.isOpen_mono (hU i) (isOpen_ker_ρ M)
  have (i : Fin n) : Finite (Field.absoluteGaloisGroup k ⧸ U i) :=
    Field.absoluteGaloisGroup.finite_quotient_of_isOpen (U i) (hopen i)
  let P := Rep.of (Representation.directSum fun i ↦
    Representation.ofMulAction ℤ (Field.absoluteGaloisGroup k) (Field.absoluteGaloisGroup k ⧸ U i))
  let f : P ⟶ M.obj := Rep.ofHom f₀
  have hperm : P.ρ.IsPermutation :=
    .directSum fun i ↦ Representation.isPermutation_ofMulAction (Field.absoluteGaloisGroup k ⧸ U i)
  have hker : M.obj.ρ.ker ≤ P.ρ.ker := fun σ hσ ↦ by
    refine DirectSum.linearMap_ext _ fun i ↦ (MonoidAlgebra.basis _ ℤ).ext fun q ↦ ?_
    have hσU : MulAction.toPermHom _ (Field.absoluteGaloisGroup k ⧸ U i) σ = 1 :=
      MonoidHom.mem_ker.1 <| (U i).normalCore_eq_ker.le <|
        Subgroup.normal_le_normalCore.2 (hU i) hσ
    have hq : σ • q = q := congrArg (· q) hσU
    simp [P, DirectSum.lmap_lof, hq]
  have hf (σ : Field.absoluteGaloisGroup k) :
      LinearMap.ker f.hom.toLinearMap ≤ (LinearMap.ker f.hom.toLinearMap).comap (P.ρ σ) :=
    fun _ hx ↦ f.hom.ker.apply_mem_toSubmodule σ hx
  have : Module.Free ℤ P := hperm.free
  have : Module.Finite ℤ P := inferInstanceAs (Module.Finite ℤ (DirectSum _ _))
  let N := Rep.subrepresentation P (LinearMap.ker f.hom.toLinearMap) hf
  have hP : galoisLatticeProperty k P := (galoisLatticeProperty_iff_isOpen_ker k P).2
    ⟨⟨‹_›, ‹_›⟩, Subgroup.isOpen_mono hker (isOpen_ker_ρ M)⟩
  have hinj : Function.Injective (Rep.subtype P _ hf).hom :=
    Rep.coe_subtype_hom P _ hf ▸ Submodule.injective_subtype _
  have hkerN : M.obj.ρ.ker ≤ N.ρ.ker :=
    hker.trans ((Rep.subtype P _ hf).hom.ker_le_ker_of_injective hinj)
  have hN : galoisLatticeProperty k N := (galoisLatticeProperty_iff_isOpen_ker k N).2
    ⟨⟨inferInstanceAs (Module.Free ℤ (LinearMap.ker f.hom.toLinearMap)),
      inferInstanceAs (Module.Finite ℤ (LinearMap.ker f.hom.toLinearMap))⟩,
      Subgroup.isOpen_mono hkerN (isOpen_ker_ρ M)⟩
  exact ⟨⟨P, hP⟩, ⟨N, hN⟩, ObjectProperty.homMk (Rep.subtype P _ hf),
    ObjectProperty.homMk f, hperm, hker, hinj,
    Rep.coe_subtype_hom P _ hf ▸ LinearMap.exact_subtype_ker_map f.hom.toLinearMap, hsurj⟩

end GaloisLatticeCat

end TauCeti
