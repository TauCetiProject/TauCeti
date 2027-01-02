/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.AdjointAction.InnerAutomorphismGroup
public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.CenterFinite
public import TauCeti.RepresentationTheory.GKModule.Schur
import TauCeti.Algebra.Lie.UniversalEnveloping.Abelian
import TauCeti.Algebra.Lie.UniversalEnveloping.InnerAutomorphism
import TauCeti.RingTheory.Finiteness.Cofinite

/-!
# Adjoint covariance of the enveloping-algebra action on `(𝔤, K)`-modules

Let `M` be a `(𝔤, K)`-module, so that `ρ g ⁅x, v⁆ = ⁅Ad g x, ρ g v⁆` for `g ∈ K` and `x ∈ 𝔤`. Each
`Ad g` is a Lie algebra endomorphism of `𝔤` and induces an algebra endomorphism `Ad g` of `U(𝔤)`.
The covariance extends from `𝔤` to the whole enveloping algebra: `ρ g (u v) = (Ad g u) (ρ g v)`.

Consequently a central element of `U(𝔤)` fixed by `Ad g` acts by an operator commuting with `ρ g`.
When `Ad(K)` fixes the centre `Z(U(𝔤))` pointwise, the action of `Z(U(𝔤))` commutes with `K`, and
Schur's lemma gives the infinitesimal character of an irreducible admissible `(𝔤, K)`-module from
the adjoint action alone. In characteristic zero this holds when every element of `K` acts on `𝔤` by
an inner automorphism, that is, an element of the group `Int 𝔤` (`TauCeti.intLieAlgebra`) generated
by the `exp (ad x)` with `ad x` nilpotent; the group `K` need not be connected.

When the centre commutes with `K`, composing an intertwining map `j` into `M` with the action of a
central element gives an intertwining map again. If the maps obtained in this way form a
finite-dimensional space, and a central element that vanishes on the image of `j` vanishes on `M`,
then the annihilator of `M` in the centre has finite codimension.

## Main definitions

* `TauCeti.GKModule.centralActionComp`: the linear map sending a central element `z` to the
  composite of the action of `z` with a fixed intertwining map.

## Main statements

* `TauCeti.GKModule.map_representation`: the action of `K` is covariant for the actions of `K` and
  of `U(𝔤)`.
* `TauCeti.GKModule.map_centralAction_of_map_eq`: a central element of `U(𝔤)` fixed by `Ad g`
  acts by an operator commuting with `ρ g`.
* `TauCeti.GKModule.exists_algEquiv_map_centralAction`: an element of a group `K` moves the
  operators of `Z(U(𝔤))` by an automorphism of `Z(U(𝔤))`.
* `TauCeti.GKModule.Hom.map_representation`: a morphism intertwines the actions of `U(𝔤)`.
* `TauCeti.GKModule.map_centralAction_of_injective`,
  `TauCeti.GKModule.map_centralAction_of_surjective`: if the actions of `g ∈ K` and of a central
  element commute on a module, then they commute on its submodules and quotients.
* `TauCeti.GKModule.isCenterFinite_apply`: a group `K` preserves the vectors killed by an ideal of
  finite codimension in `Z(U(𝔤))`.
* `TauCeti.GKModule.exists_finiteDimensional_lie_mem_ρ_mem`: for commutative `𝔤` with trivial action
  of `K`, a vector killed by such an ideal lies in a finite-dimensional subspace stable under `𝔤`
  and `K`.
* `TauCeti.GKModule.finiteDimensional_quotient_ker_centralAction_of_finiteDimensional_range`: the
  criterion above for the annihilator in the centre to have finite codimension.
* `TauCeti.GKModule.IsIrreducible.exists_hasInfinitesimalCharacter_of_map_eq`: an irreducible
  admissible `(𝔤, K)`-module has an infinitesimal character when `Ad(K)` fixes `Z(U(𝔤))`.
* `TauCeti.GKModule.IsIrreducible.exists_hasInfinitesimalCharacter_of_trivial`: in particular when
  `K` acts trivially on `𝔤`.
* `TauCeti.GKModule.IsIrreducible.exists_hasInfinitesimalCharacter_of_mem_intLieAlgebra`: and, in
  characteristic zero, when `K` acts on `𝔤` by inner automorphisms.

## References

* J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, Israel J.
  Math. 199 (2014), 45–111, §4.1.
-/

public section

namespace TauCeti.GKModule

open Representation _root_.TauCeti.UniversalEnvelopingAlgebra

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [IsLieAction Ad] {V : Type*} [AddCommGroup V] [Module k V]
  [LieRingModule 𝔤 V] [LieModule k 𝔤 V]

/-- **Adjoint covariance of the `U(𝔤)`-action.** The action of `g ∈ K` on a `(𝔤, K)`-module
intertwines the action of `u ∈ U(𝔤)` with that of its image under the algebra endomorphism of
`U(𝔤)` induced by `Ad g`. -/
theorem map_representation (M : GKModule Ad V) (g : K) (u : UniversalEnvelopingAlgebra k 𝔤)
    (v : V) :
    M.ρ g (representation k 𝔤 V u v) =
      representation k 𝔤 V (map k (Ad.toLieHom g) u) (M.ρ g v) :=
  _root_.UniversalEnvelopingAlgebra.map_representation_of_map_lie _ (M.ρ g)
    (fun x w ↦ by rw [toLieHom_apply]; exact M.map_lie g x w) u v

/-- A central element of `U(𝔤)` fixed by the algebra endomorphism induced by `Ad g` acts on a
`(𝔤, K)`-module by an operator commuting with `ρ g`. -/
theorem map_centralAction_of_map_eq (M : GKModule Ad V) {g : K}
    {z : Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤)}
    (hz : map k (Ad.toLieHom g) (z : UniversalEnvelopingAlgebra k 𝔤) = z) (v : V) :
    M.ρ g (centralAction k 𝔤 V z v) = centralAction k 𝔤 V z (M.ρ g v) := by
  rw [centralAction_apply, centralAction_apply, map_representation, hz]

/-- For a group `K`, the action of `a ∈ K` on a `(𝔤, K)`-module intertwines the action of the centre
of `U(𝔤)` with its twist by an automorphism of the centre, the one induced by `Ad a`. -/
theorem exists_algEquiv_map_centralAction {K : Type*} [Group K] {Ad : Representation k K 𝔤}
    [IsLieAction Ad] (M : GKModule Ad V) (a : K) :
    ∃ e : Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤) ≃ₐ[k]
        Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤),
      (∀ z, (e z : UniversalEnvelopingAlgebra k 𝔤) = map k (Ad.toLieHom a) z) ∧
        ∀ z v, M.ρ a (centralAction k 𝔤 V z v) = centralAction k 𝔤 V (e z) (M.ρ a v) := by
  let e : 𝔤 ≃ₗ⁅k⁆ 𝔤 := LieEquiv.ofBijective (Ad.toLieHom a) <| by
    simpa only [funext (Ad.toLieHom_apply a)] using Ad.apply_bijective a
  refine ⟨Subalgebra.centerCongr (mapEquiv k e), fun z ↦ ?_, map_centralAction_of_map_lie e (M.ρ a)
    fun x v ↦ (M.map_lie a x v).trans (by rw [LieEquiv.ofBijective_apply, Ad.toLieHom_apply])⟩
  have he : e.toLieHom = Ad.toLieHom a := LieHom.ext fun x ↦ LieEquiv.ofBijective_apply _ _ x
  rw [← he, ← mapEquiv_toAlgHom, AlgEquiv.toAlgHom_apply]
  exact Subalgebra.centerCongr_apply_coe _ z

section Hom

variable {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule 𝔤 W] [LieModule k 𝔤 W]
  {M : GKModule Ad V} {N : GKModule Ad W}

/-- A morphism of `(𝔤, K)`-modules intertwines the actions of `U(𝔤)`. -/
@[simp]
theorem Hom.map_representation (φ : Hom M N) (u : UniversalEnvelopingAlgebra k 𝔤) (v : V) :
    φ (representation k 𝔤 V u v) = representation k 𝔤 W u (φ v) := by
  simpa only [Hom.coe_toLieModuleHom] using
    UniversalEnvelopingAlgebra.map_representation k 𝔤 V W φ.toLieModuleHom u v

/-- If the actions of `g ∈ K` and of a central element `z` of `U(𝔤)` commute on a `(𝔤, K)`-module,
then they commute on every `(𝔤, K)`-module that embeds in it. -/
theorem map_centralAction_of_injective (φ : Hom M N) (hφ : Function.Injective φ) {g : K}
    {z : Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤)}
    (hz : ∀ w, N.ρ g (centralAction k 𝔤 W z w) = centralAction k 𝔤 W z (N.ρ g w)) (v : V) :
    M.ρ g (centralAction k 𝔤 V z v) = centralAction k 𝔤 V z (M.ρ g v) := by
  simp only [centralAction_apply] at hz ⊢
  exact hφ (by rw [φ.map_ρ_apply, φ.map_representation, hz, φ.map_representation, φ.map_ρ_apply])

/-- If the actions of `g ∈ K` and of a central element `z` of `U(𝔤)` commute on a `(𝔤, K)`-module,
then they commute on every quotient of it. -/
theorem map_centralAction_of_surjective (φ : Hom M N) (hφ : Function.Surjective φ) {g : K}
    {z : Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤)}
    (hz : ∀ v, M.ρ g (centralAction k 𝔤 V z v) = centralAction k 𝔤 V z (M.ρ g v)) (w : W) :
    N.ρ g (centralAction k 𝔤 W z w) = centralAction k 𝔤 W z (N.ρ g w) := by
  obtain ⟨v, rfl⟩ := hφ w
  simp only [centralAction_apply] at hz ⊢
  rw [← φ.map_representation, ← φ.map_ρ_apply, hz, φ.map_representation, φ.map_ρ_apply]

end Hom

/-- **The action of a group `K` preserves finiteness under the centre.** The ideal of `Z(U(𝔤))`
killing `v` is moved by the automorphism that `Ad a` induces on the centre, so `Ad(K)` need not fix
the centre. -/
theorem isCenterFinite_apply {K : Type*} [Group K] {Ad : Representation k K 𝔤} [IsLieAction Ad]
    (M : GKModule Ad V) {v : V} (hv : IsCenterFinite k 𝔤 v) (a : K) :
    IsCenterFinite k 𝔤 (M.ρ a v) :=
  have ⟨e, _, he⟩ := M.exists_algEquiv_map_centralAction a
  hv.map_of_intertwining (M.ρ a) e.surjective fun z ↦ he z v

/-- If `𝔤` is commutative and `K` acts trivially on it, then a vector finite under the centre of
`U(𝔤)` lies in a finite-dimensional subspace stable under `𝔤` and `K`. -/
theorem exists_finiteDimensional_lie_mem_ρ_mem [IsLieAbelian 𝔤] [Ad.IsTrivial] (M : GKModule Ad V)
    {v : V} (hv : IsCenterFinite k 𝔤 v) :
    ∃ S : Submodule k V, FiniteDimensional k S ∧ v ∈ S ∧ (∀ x : 𝔤, ∀ w ∈ S, ⁅x, w⁆ ∈ S) ∧
      ∀ a, ∀ w ∈ S, M.ρ a w ∈ S := by
  -- `U(𝔤)` is its own centre, so `U(𝔤) v` is finite-dimensional. Enlarge it for `K`.
  let S₁ := LinearMap.range ((centralAction k 𝔤 V).toLinearMap.flip v)
  have : FiniteDimensional k S₁ := Module.Finite.iff_fg.2 (isCenterFinite_iff_fg_range.1 hv)
  have h₁ (x : 𝔤) : S₁ ≤ S₁.comap (LieModule.toEnd k 𝔤 V x) := by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨_, ι_mem_center k 𝔤 x⟩ * z, by simp [centralAction_apply]⟩
  obtain ⟨S₂, hS₂, h₁₂, h₂⟩ :=
    Representation.exists_finiteDimensional_subrepresentation_ge (ρ := M.ρ) S₁
      fun w _ ↦ M.isGFinite w
  have hK (x : 𝔤) (a : K) : Commute (LieModule.toEnd k 𝔤 V x) (M.ρ a) :=
    LinearMap.ext fun w ↦ by simp [M.map_lie, Representation.isTrivial_apply]
  exact ⟨S₂.toSubmodule, hS₂, h₁₂ ⟨1, by simp⟩, fun x _ hw ↦ h₂ _ (hK x) (h₁ x) hw,
    fun a _ hw ↦ S₂.apply_mem_toSubmodule a hw⟩

/-- When the centre of `U(𝔤)` commutes with `K` on `M`, composing an intertwining map `j` into `M`
with the action of a central element `z` gives an intertwining map, linearly in `z`. For the
inclusion of a subrepresentation this is the restriction of `z` to it. -/
noncomputable def centralActionComp {S : Type*} [AddCommGroup S] [Module k S]
    {σ : Representation k K S} {M : GKModule Ad V}
    (hZ : ∀ (g : K) (z : Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤)) (v : V),
      M.ρ g (centralAction k 𝔤 V z v) = centralAction k 𝔤 V z (M.ρ g v))
    (j : IntertwiningMap σ M.ρ) :
    Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤) →ₗ[k] IntertwiningMap σ M.ρ where
  toFun z := ((centralAction k 𝔤 V z).comp j.toLinearMap).intertwiningMap_of_isIntertwiningMap _ _
    fun g s ↦ by
      simp only [LinearMap.comp_apply, IntertwiningMap.toLinearMap_apply, j.isIntertwining, hZ]
  map_add' z z' := by ext s; simp
  map_smul' c z := by ext s; simp

@[simp]
theorem centralActionComp_apply {S : Type*} [AddCommGroup S] [Module k S]
    {σ : Representation k K S} {M : GKModule Ad V}
    (hZ : ∀ (g : K) (z : Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤)) (v : V),
      M.ρ g (centralAction k 𝔤 V z v) = centralAction k 𝔤 V z (M.ρ g v))
    (j : IntertwiningMap σ M.ρ) (z : Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤)) (s : S) :
    centralActionComp hZ j z s = centralAction k 𝔤 V z (j s) :=
  (rfl)

/-- Let the centre of `U(𝔤)` commute with `K` on `M`, and let `j` be an intertwining map into `M`
such that a central element acts by zero on `M` as soon as it kills the image of `j`. If the
composites of `j` with the actions of central elements form a finite-dimensional space, then the
annihilator of `M` in the centre has finite codimension. -/
theorem finiteDimensional_quotient_ker_centralAction_of_finiteDimensional_range
    {S : Type*} [AddCommGroup S] [Module k S] {σ : Representation k K S} {M : GKModule Ad V}
    (hZ : ∀ (g : K) (z : Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤)) (v : V),
      M.ρ g (centralAction k 𝔤 V z v) = centralAction k 𝔤 V z (M.ρ g v))
    (j : IntertwiningMap σ M.ρ) [FiniteDimensional k (centralActionComp hZ j).range]
    (hj : ∀ z, (∀ s, centralAction k 𝔤 V z (j s) = 0) → centralAction k 𝔤 V z = 0) :
    FiniteDimensional k (Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤) ⧸
      RingHom.ker (centralAction k 𝔤 V :
        Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤) →+* Module.End k V)) := by
  refine (Submodule.cofg_restrictScalars_iff_finite_quotient k _).1 <| Submodule.CoFG.of_le
    (fun z hz ↦ hj z fun s ↦ ?_)
    (Submodule.range_fg_iff_ker_cofg.1 (Module.Finite.iff_fg.1 ‹_›))
  rw [← centralActionComp_apply hZ, LinearMap.mem_ker.1 hz, IntertwiningMap.coe_zero,
    Pi.zero_apply]

/-- **An irreducible admissible `(𝔤, K)`-module has an infinitesimal character** when the algebra
endomorphisms of `U(𝔤)` induced by `Ad(K)` fix the centre `Z(U(𝔤))` pointwise. The centre then
commutes with `K` by `TauCeti.GKModule.map_centralAction_of_map_eq`, and
`TauCeti.GKModule.IsIrreducible.exists_hasInfinitesimalCharacter` applies. -/
theorem IsIrreducible.exists_hasInfinitesimalCharacter_of_map_eq [IsAlgClosed k]
    {M : GKModule Ad V} (hM : M.IsIrreducible) (hadm : M.ρ.HasFiniteMultiplicities)
    (hZ : ∀ (g : K) (z : Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤)),
      map k (Ad.toLieHom g) (z : UniversalEnvelopingAlgebra k 𝔤) = z) :
    ∃ χ : Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤) →ₐ[k] k,
      HasInfinitesimalCharacter k 𝔤 V χ :=
  hM.exists_hasInfinitesimalCharacter hadm fun g z ↦ M.map_centralAction_of_map_eq (hZ g z)

/-- **An irreducible admissible `(𝔤, K)`-module for the trivial action of `K` on `𝔤` has an
infinitesimal character**: `Ad g` induces the identity of `U(𝔤)`. -/
theorem IsIrreducible.exists_hasInfinitesimalCharacter_of_trivial [IsAlgClosed k]
    {M : GKModule (Representation.trivial k K 𝔤) V} (hM : M.IsIrreducible)
    (hadm : M.ρ.HasFiniteMultiplicities) :
    ∃ χ : Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤) →ₐ[k] k,
      HasInfinitesimalCharacter k 𝔤 V χ := by
  refine hM.exists_hasInfinitesimalCharacter_of_map_eq hadm fun g z ↦ ?_
  have : (Representation.trivial k K 𝔤).toLieHom g = LieHom.id :=
    LieHom.ext fun _ ↦ by simp
  rw [this, map_id, AlgHom.id_apply]

section Inner

variable [CharZero k] [LieAlgebra ℚ 𝔤]

/-- The centre of `U(𝔤)` acts on a `(𝔤, K)`-module by operators commuting with every `g ∈ K` that
acts on `𝔤` by an inner automorphism. -/
theorem map_centralAction_of_mem_intLieAlgebra (M : GKModule Ad V) {g : K}
    {φ : LinearMap.GeneralLinearGroup k 𝔤} (hφ : φ ∈ intLieAlgebra k 𝔤)
    (hg : ∀ x, Ad g x = φ • x) (z : Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤)) (v : V) :
    M.ρ g (centralAction k 𝔤 V z v) = centralAction k 𝔤 V z (M.ρ g v) :=
  M.map_centralAction_of_map_eq
    (map_eq_self_of_mem_intLieAlgebra hφ (by simpa using hg) z.property) v

/-- **An irreducible admissible `(𝔤, K)`-module has an infinitesimal character** when every element
of `K` acts on `𝔤` by an inner automorphism. -/
theorem IsIrreducible.exists_hasInfinitesimalCharacter_of_mem_intLieAlgebra [IsAlgClosed k]
    {M : GKModule Ad V} (hM : M.IsIrreducible) (hadm : M.ρ.HasFiniteMultiplicities)
    (hAd : ∀ g : K, ∃ φ ∈ intLieAlgebra k 𝔤, ∀ x, Ad g x = φ • x) :
    ∃ χ : Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤) →ₐ[k] k,
      HasInfinitesimalCharacter k 𝔤 V χ :=
  hM.exists_hasInfinitesimalCharacter hadm fun g ↦
    have ⟨_, hφ, hg⟩ := hAd g
    M.map_centralAction_of_mem_intLieAlgebra hφ hg

end Inner

end TauCeti.GKModule
