/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.MixedPoint
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Character
public import TauCeti.RepresentationTheory.WeilDeligne.Geometric.GroupValued

import TauCeti.RepresentationTheory.WeilDeligne.Local.Geometric.Character

/-!
# Geometric characters of split tori

Let `T` be the split torus over a nonarchimedean local field `K` with coordinates indexed by a
finite set `σ`, so that `T(K) = (Kˣ)^σ`. The dual torus `T̂` is again a split torus with coordinates
indexed by `σ`. A parameter `φ : W_K → T̂(E)` with open kernel, for a field `E` of characteristic
zero, has components `φ_i : W_K → Eˣ`, each of which corresponds by local class field theory to a
smooth character `χ_i` of `Kˣ`. The character of `T(K)` attached to `φ` is `χ(t) = ∏ i, χ_i(t_i)`
(`TauCeti.ClassFieldTheory.splitTorusCharacter`).

The parameter `φ` is geometric relative to `q` (`TauCeti.HopfAlgebra.IsGeometricHom`) exactly when
all values of `χ` are Weil `q`-numbers of integer weights
(`TauCeti.ClassFieldTheory.isGeometricHom_iff_forall_splitTorusCharacter`). It suffices to test the
finitely many values of `χ` at a uniformizer in one coordinate
(`TauCeti.ClassFieldTheory.isGeometricHom_iff_splitTorusCharacter_mulSingle`).

## Main definitions

* `TauCeti.ClassFieldTheory.splitTorusCharacter`: the character of `T(K)` attached to a parameter
  with values in the dual torus.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §3.2, Proposition 3.10(2) and its proof.
-/

public section

noncomputable section

open WithConv TauCeti.HopfAlgebra

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {σ : Type*} {k E : Type*} [Field k] [Field E] [Algebra k E]
  (φ : WeilGroup K →* WithConv (MonoidAlgebra k (Multiplicative (σ →₀ ℤ)) →ₐ[k] E))
  (hφ : IsOpen (φ.ker : Set (WeilGroup K)))

/-- The `i`-th component of a parameter with values in a split torus, a smooth character of the
Weil group. -/
def splitTorusComponent (i : σ) : openKerHom (WeilGroup K) Eˣ :=
  ⟨((Pi.evalMonoidHom _ i).comp SplitTorus.pointsMulEquiv.toMonoidHom).comp φ,
    mem_openKerHom.mpr <| Subgroup.isOpen_mono (fun w hw ↦ by simp [MonoidHom.mem_ker.mp hw]) hφ⟩

@[simp]
theorem splitTorusComponent_apply (i : σ) (w : WeilGroup K) :
    (splitTorusComponent φ hφ i).val w = SplitTorus.pointsMulEquiv (φ w) i :=
  (rfl)

variable [Fintype σ]

/-- **The character of a split torus attached to a parameter.** For the split torus `T` with
coordinates indexed by `σ`, the parameter `φ : W_K → T̂(E)` gives the character
`χ(t) = ∏ i, χ_i(t_i)` of `T(K)`, where `χ_i` is the character of `Kˣ` corresponding to the `i`-th
component of `φ` by local class field theory. -/
def splitTorusCharacter :
    WithConv (MonoidAlgebra K (Multiplicative (σ →₀ ℤ)) →ₐ[K] K) →* Eˣ :=
  (∏ i, (artinCharacter (splitTorusComponent φ hφ i)).val.comp (Pi.evalMonoidHom _ i)).comp
    SplitTorus.pointsMulEquiv.toMonoidHom

theorem splitTorusCharacter_apply
    (t : WithConv (MonoidAlgebra K (Multiplicative (σ →₀ ℤ)) →ₐ[K] K)) :
    splitTorusCharacter φ hφ t =
      ∏ i, (artinCharacter (splitTorusComponent φ hφ i)).val (SplitTorus.pointsMulEquiv t i) := by
  simp [splitTorusCharacter]

/-- On the `i`-th coordinate subgroup `Kˣ` of `T(K)`, the character attached to `φ` is the character
of `Kˣ` corresponding to the `i`-th component of `φ`. -/
theorem splitTorusCharacter_mulSingle [DecidableEq σ] (i : σ) (x : Kˣ) :
    splitTorusCharacter φ hφ (SplitTorus.pointsMulEquiv.symm (Pi.mulSingle i x)) =
      (artinCharacter (splitTorusComponent φ hφ i)).val x := by
  rw [splitTorusCharacter_apply, MulEquiv.apply_symm_apply, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

variable [Algebra ℚ E] {q : ℝ}

/-- **Geometricity of a parameter of a split torus is tested on the coordinate uniformizers.** For
`q > 1`, the parameter `φ` is geometric exactly when the attached character of `T(K)` takes, at the
point with one coordinate a uniformizer `ϖ` and the others `1`, a value which is a Weil `q`-number
of some integer weight. -/
theorem isGeometricHom_iff_splitTorusCharacter_mulSingle [DecidableEq σ] (hq : 1 < q) {ϖ : Kˣ}
    (hϖ : IsUniformizer K ϖ) :
    IsGeometricHom φ q ↔ ∀ i, ∃ n : ℤ, IsWeilNumber q n
      (splitTorusCharacter φ hφ (SplitTorus.pointsMulEquiv.symm (Pi.mulSingle i ϖ)) : E) := by
  simp only [isGeometricHom_iff, SplitTorus.isMixedPoint_iff hq, splitTorusCharacter_mulSingle,
    ← isGeometric_ofLinearCharacter_iff_artinCharacter _ hϖ,
    Representation.isGeometric_ofLinearCharacter_iff, splitTorusComponent_apply]
  exact forall_comm

/-- **Geometric characters of split tori.** The parameter `φ` is geometric relative to `q` exactly
when all values of the attached character of `T(K)` are Weil `q`-numbers of integer weights. -/
theorem isGeometricHom_iff_forall_splitTorusCharacter :
    IsGeometricHom φ q ↔
      ∀ t, ∃ n : ℤ, IsWeilNumber q n (splitTorusCharacter φ hφ t : E) := by
  classical
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
  refine ⟨fun h t ↦ ?_, fun h ↦ (isGeometricHom_iff_splitTorusCharacter_mulSingle φ hφ
    (h 1).choose_spec.one_lt hϖ).mpr fun i ↦ h _⟩
  have hq : 1 < q := (h.isMixedPoint 1).one_lt
  have hi (i : σ) (x : Kˣ) :
      ∃ n : ℤ, IsWeilNumber q n ((artinCharacter (splitTorusComponent φ hφ i)).val x : E) := by
    refine (isGeometric_ofLinearCharacter_iff_forall_artinCharacter _).mp ?_ x
    rw [isGeometric_ofLinearCharacter_iff_artinCharacter _ hϖ, ← splitTorusCharacter_mulSingle]
    exact (isGeometricHom_iff_splitTorusCharacter_mulSingle φ hφ hq hϖ).mp h i
  refine exists_isWeilNumber_of_mem_closure hq
    (S := {u : Eˣ | ∃ n : ℤ, IsWeilNumber q n (u : E)}) (fun _ hu ↦ hu) ?_
  rw [splitTorusCharacter_apply]
  exact prod_mem fun i _ ↦ Subgroup.subset_closure (hi i _)

end TauCeti.ClassFieldTheory
