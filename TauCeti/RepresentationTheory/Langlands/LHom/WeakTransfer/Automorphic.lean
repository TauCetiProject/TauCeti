/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.LocalMap.Absolute
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Form
public import TauCeti.RepresentationTheory.Automorphic.JointModule
public import TauCeti.RepresentationTheory.Langlands.LHom.WeakTransfer.GeneralLinear
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.Reductive.GeneralLinear

/-!
# Weak functoriality for two reductive groups over a number field

Let `H` and `G` be connected reductive groups over a number field `F`, with complex dual groups
`H^∨` and `G^∨`, and let `G` be quasi-split. Let `W_F` be the Weil group of `F` and let
`φ : H^∨(ℂ) ⋊ W_F → G^∨(ℂ) ⋊ W_F` be an admissible L-homomorphism. The principle of functoriality of
Langlands, in its weak form, asserts that for every automorphic representation `π` of `H(𝔸_F)`
there is an automorphic representation `Π` of `G(𝔸_F)` such that at almost all finite places `v`
the following holds: `v` is spherical for `π` and `Π`, the restriction `φ_v` of `φ` to `v` is
unramified, and `c_v(Π) = φ_v(c_v(π))` for the spherical classes `c_v`. This file states the
principle as a proposition, `TauCeti.Langlands.LHom.FunctorialityW`. It is a definition and not a
theorem: the principle is a conjecture. In the code the coordinate Hopf algebras of the two groups
are `H` and `H'`, and those of their dual groups are `A` and `A'`.

The data of the statement are the following.

* At every finite place `v` an embedding `j v` of the separable closure of `F` in that of `F_v`. It
  determines the local Weil map `W_{F_v} → W_F`.
* For both groups, automorphic data `d` (`TauCeti.AdelicPoints.AutomorphicData`). They define the
  automorphic forms. The maximal compact subgroup at infinity has to be the fixed subgroup of a
  reductive Cartan datum, which is a condition on `G(F_∞)` as a real reductive group.
* For both groups, Satake parameters at every finite place
  (`TauCeti.Langlands.GlobalSphericalParametrization`).

The definition makes sense for all affine groups of finite type with such data. It is the principle
of functoriality if the groups and `φ` are as above, and if the dual groups with their actions and
the Satake parameters are those of `H` and `G`. What this means for the Satake parameters is
explained in `TauCeti.RepresentationTheory.Langlands.SatakeParameter.Reductive.Basic`.

## Main definitions

* `TauCeti.Langlands.GlobalSphericalParametrization`: Satake parameters at all finite places, for
  the local Weil maps.
* `TauCeti.AdelicPoints.AutomorphicData.automorphicSphericalSystems`: the systems of spherical
  classes of all automorphic representations.
* `TauCeti.Langlands.LHom.FunctorialityW`, `TauCeti.Langlands.LHom.FunctorialityΓ`: weak
  functoriality for the Weil form and the Galois form of the L-group.

## Main results

* `TauCeti.Langlands.LHom.functorialityW_smul_iff`, `TauCeti.Langlands.LHom.functorialityW_conj_iff`
  and `TauCeti.Langlands.LHom.functorialityW_congr`: functoriality depends only on the equivalence
  class of `φ`, it does not depend on the embeddings `j v`, and it does not depend on the subgroups
  and the Satake parameters at finitely many places.
* `TauCeti.Langlands.LHom.functorialityW_id`: functoriality along the identity, if the spherical
  Hecke algebras are commutative.
* `TauCeti.Langlands.LHom.FunctorialityW.comp`: functoriality along composites.
* `TauCeti.Langlands.LHom.FunctorialityW.eventually_isSemisimple_mapConjClass`: if functoriality
  holds along `φ`, then `φ_v(c_v(π))` is semisimple at almost all places. This is why `φ` has to be
  admissible.
* `TauCeti.Langlands.LHom.functorialityW_generalLinear_iff`: for `GL_n` and `GL_m`, functoriality is
  the existence of weak lifts in the sense of `TauCeti.Langlands.LHom.IsWeakLift`.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§15 and 17.
* J. Arthur, *The principle of functoriality*, Bull. Amer. Math. Soc. 40 (2003), §4.
* R. P. Langlands, *On the notion of an automorphic representation*, Proc. Sympos. Pure Math. 33,
  Part 1 (1979).
-/

public section

noncomputable section

open CategoryTheory Filter IsDedekindDomain NumberField TauCeti.AdelicPoints
  TauCeti.ClassFieldTheory TauCeti.GKModule.CommutingAction TauCeti.IntegralModel
  TauCeti.adelicSmoothFunctions Matrix
open TauCeti.Langlands.LGroup (LocalClasses)
open scoped SemidirectProduct TauCeti.CommHopfAlgCat
open TauCeti.GeneralLinear (coordinateHopfAlgebra pointsMulEquiv)
open scoped ContDiff Manifold NumberField NumberField.InfinitePlace.Completion TensorProduct

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

open PointTopology

variable {F : Type} [Field F] [NumberField F]
  {H H' H'' : Type} [CommRing H] [HopfAlgebra F H] [Algebra.Smooth F H]
  [CommRing H'] [HopfAlgebra F H'] [Algebra.Smooth F H']
  [CommRing H''] [HopfAlgebra F H''] [Algebra.Smooth F H'']
  {A A' A'' : _root_.CommHopfAlgCat.{0} ℂ}

/-! ### The systems of spherical classes of automorphic representations -/

variable (F) in
/-- At every finite place an embedding of the separable closure of `F` in that of `F_v`. -/
abbrev Langlands.LocalEmbeddings : Type :=
  ∀ v : HeightOneSpectrum (𝓞 F), SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)

variable (H) in
/-- **Satake parameters at all finite places**, for an action `σ` of the Weil group `W_F` on the
dual group and for the local Weil maps of the embeddings `j v`. Inertia is the kernel of the degree,
and the parameters lie over the arithmetic Frobenius elements. -/
abbrev Langlands.GlobalSphericalParametrization (j : Langlands.LocalEmbeddings F)
    (σ : GlobalWeilGroup F →* Aut A) [Finite σ.range] : Type :=
  ∀ v : HeightOneSpectrum (𝓞 F), Langlands.SphericalParametrization F H v σ
    ((j v).localWeilMap : WeilGroup (v.adicCompletion F) →* GlobalWeilGroup F)
    (weilDegree (v.adicCompletion F)).ker (weilFrobenius (v.adicCompletion F))

namespace AdelicPoints.AutomorphicData

/-- **The condition on the maximal compact subgroup at infinity** under which the automorphic forms
are a module for the Lie algebra: the chosen subgroup `K_∞` of `∏_w G(F_w)` is the fixed subgroup of
a reductive Cartan datum. -/
abbrev HasReductiveCartanDatum (d : AutomorphicData F H) : Prop :=
  ∃ C : Lie.ReductiveCartanDatum (infinitePointsModel F H) (∀ w, InfiniteLocalPoints F H w),
    C.fixedSubgroup = d.compactSubgroupAtInfinity

variable {d : AutomorphicData F H} (hd : d.HasReductiveCartanDatum)
  {j : Langlands.LocalEmbeddings F} {σ : GlobalWeilGroup F →* Aut A} [Finite σ.range]

/-- **The systems of spherical classes of all automorphic representations** of `G = Spec H`: the
families `v ↦ c_v(π)`, where `π` runs through the irreducible admissible subquotients of the joint
module of automorphic forms. -/
def automorphicSphericalSystems (s : Langlands.GlobalSphericalParametrization H j σ) :
    Set (∀ v, LocalClasses σ ((j v).localWeilMap : _ →* GlobalWeilGroup F)
      (weilDegree (v.adicCompletion F)).ker ℂ) :=
  (automorphicFormsAction hd d.groupHeight
    (rationalSubgroupOfInfinitePlacesFinite (𝓞 F) F H)).sphericalSystems s

/-- The systems of all automorphic representations are the spherical systems of the joint module of
automorphic forms. -/
theorem automorphicSphericalSystems_def (s : Langlands.GlobalSphericalParametrization H j σ) :
    d.automorphicSphericalSystems hd s = (automorphicFormsAction hd d.groupHeight
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 F) F H)).sphericalSystems s :=
  (rfl)

/-- **Automorphic systems from representations**: the spherical system of every irreducible
admissible subquotient `B` of the module of automorphic forms, in any universe, is one of the
systems of `d`. -/
theorem mem_automorphicSphericalSystems {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel F H)
      (∀ w, InfiniteLocalPoints F H w)) V]
    [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra (infinitePointsModel F H)
      (∀ w, InfiniteLocalPoints F H w)) V]
    {N : GKModule ((Lie.complexAd (infinitePointsModel F H) (∀ w, InfiniteLocalPoints F H w)).comp
      d.compactSubgroupAtInfinity.subtype) V}
    {B : N.CommutingAction (FiniteAdelicPoints (𝓞 F) F H)}
    (hB : B.IsIrreducibleAdmissibleSubquotientOf (automorphicFormsAction hd d.groupHeight
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 F) F H)))
    (s : Langlands.GlobalSphericalParametrization H j σ) :
    (fun v ↦ (s v).classes B.ρ) ∈ d.automorphicSphericalSystems hd s :=
  mem_sphericalSystems_of_isIrreducibleAdmissibleSubquotientOf s hB

variable {hd} in
/-- Every system of `d` is the spherical system of an automorphic representation, which can be taken
as a quotient of stable submodules of the module of automorphic forms. -/
theorem mem_automorphicSphericalSystems_iff
    {s : Langlands.GlobalSphericalParametrization H j σ} {c} :
    c ∈ d.automorphicSphericalSystems hd s ↔
      let X := automorphicFormsAction hd d.groupHeight
        (rationalSubgroupOfInfinitePlacesFinite (𝓞 F) F H)
      ∃ U, ∃ (hU : X.IsStable U), ∃ T, ∃ (hT : (X.submodule U hU).IsStable T),
        ((X.submodule U hU).quotient T hT).IsIrreducibleAdmissibleSubquotientOf X ∧
          (fun v ↦ (s v).classes ((X.submodule U hU).quotient T hT).ρ) = c :=
  mem_sphericalSystems_iff

end AdelicPoints.AutomorphicData

namespace Langlands.LHom

open AutomorphicData

variable {d : AutomorphicData F H} {d' : AutomorphicData F H'} {d'' : AutomorphicData F H''}
  {hd : d.HasReductiveCartanDatum} {hd' : d'.HasReductiveCartanDatum}
  {hd'' : d''.HasReductiveCartanDatum} {j j' : LocalEmbeddings F}

/-! ### The Weil form -/

section Weil

variable {σ : GlobalWeilGroup F →* Aut A} {τ : GlobalWeilGroup F →* Aut A'}
  {υ : GlobalWeilGroup F →* Aut A''} [Finite σ.range] [Finite τ.range] [Finite υ.range]

/-- **Langlands' principle of functoriality, in its weak form**, for an L-homomorphism
`φ : H^∨(ℂ) ⋊ W_F → G^∨(ℂ) ⋊ W_F`: for every automorphic representation `π` of `H(𝔸_F)` there is an
automorphic representation `Π` of `G(𝔸_F)` such that at almost all finite places `v` there are
spherical classes `c_v(π)` and `c_v(Π)`, the restriction of `φ` to `v` is unramified, and
`c_v(Π) = φ_v(c_v(π))`. This is a definition. It is the conjecture of Langlands if `H` and `G` are
connected reductive, `G` is quasi-split, `φ` is admissible and the Satake parameters `s`, `s'` are
those of `H` and `G`; see the module docstring. -/
def FunctorialityW (φ : LHom σ τ) (hd : d.HasReductiveCartanDatum)
    (s : GlobalSphericalParametrization H j σ) (hd' : d'.HasReductiveCartanDatum)
    (s' : GlobalSphericalParametrization H' j τ) : Prop :=
  φ.IsWeaklyFunctorial (fun v ↦ (j v).localWeilMap) (fun v ↦ (weilDegree (v.adicCompletion F)).ker)
    (d.automorphicSphericalSystems hd s) (d'.automorphicSphericalSystems hd' s')

variable {φ : LHom σ τ} {ψ : LHom τ υ} {s s₁ : GlobalSphericalParametrization H j σ}
  {s' s₁' : GlobalSphericalParametrization H' j τ} {s'' : GlobalSphericalParametrization H'' j υ}

/-- The definition of functoriality. -/
theorem functorialityW_iff : φ.FunctorialityW hd s hd' s' ↔
    φ.IsWeaklyFunctorial (fun v ↦ (j v).localWeilMap)
      (fun v ↦ (weilDegree (v.adicCompletion F)).ker) (d.automorphicSphericalSystems hd s)
      (d'.automorphicSphericalSystems hd' s') :=
  .rfl

/-- **Functoriality depends only on the equivalence class** of the L-homomorphism. -/
@[simp]
theorem functorialityW_smul_iff [SeparatelyContinuousMul (LGroup τ ℂ)] (g : WithConv (A' →ₐ[ℂ] ℂ)) :
    (g • φ).FunctorialityW hd s hd' s' ↔ φ.FunctorialityW hd s hd' s' :=
  isWeaklyFunctorial_smul_iff g

/-- **Functoriality does not depend on the embeddings `j v`.** If the local Weil map of `j' v` is
the conjugate of the one of `j v` by `u v`, functoriality for `j` is functoriality for `j'` and the
transported Satake parameters. Such elements `u v` exist for all `j` and `j'`, by
`AlgHom.exists_forall_localWeilMap_eq_conj`. -/
theorem functorialityW_conj_iff {u : HeightOneSpectrum (𝓞 F) → GlobalWeilGroup F}
    (hu : ∀ v w, (j' v).localWeilMap w = u v * (j v).localWeilMap w * (u v)⁻¹) :
    φ.FunctorialityW (j := j') hd (fun v ↦ (s v).conj (hu v)) hd' (fun v ↦ (s' v).conj (hu v)) ↔
      φ.FunctorialityW hd s hd' s' := by
  simp only [functorialityW_iff, automorphicSphericalSystems_def,
    sphericalSystems_conj]
  exact isWeaklyFunctorial_conj_iff hu

/-- **Functoriality depends on the Satake parameters at almost all places only.** In particular the
subgroups `K_v` can be changed at finitely many places. -/
theorem functorialityW_congr (hs : ∀ᶠ v in cofinite, s v = s₁ v)
    (hs' : ∀ᶠ v in cofinite, s' v = s₁' v) :
    φ.FunctorialityW hd s hd' s' ↔ φ.FunctorialityW hd s₁ hd' s₁' := by
  have key {s s₁ : GlobalSphericalParametrization H j σ}
      {s' s₁' : GlobalSphericalParametrization H' j τ} (hs : ∀ᶠ v in cofinite, s v = s₁ v)
      (hs' : ∀ᶠ v in cofinite, s' v = s₁' v) (h : φ.FunctorialityW hd s hd' s') :
      φ.FunctorialityW hd s₁ hd' s₁' :=
    IsWeaklyFunctorial.of_eventually_eq h
      (fun _ hc ↦ (exists_mem_sphericalSystems_eventually_eq (hs.mono fun _ ↦ .symm) hc).imp
        fun _ ↦ .imp_right (·.mono fun _ ↦ .symm))
      fun _ hc ↦ exists_mem_sphericalSystems_eventually_eq hs' hc
  exact ⟨key hs hs', key (hs.mono fun _ ↦ .symm) (hs'.mono fun _ ↦ .symm)⟩

/-- **Functoriality along composites**: functoriality along `φ` and along `ψ` implies functoriality
along `ψ ∘ φ`. -/
theorem FunctorialityW.comp (hψ : ψ.FunctorialityW hd' s' hd'' s'')
    (hφ : φ.FunctorialityW hd s hd' s') : (ψ.comp φ).FunctorialityW hd s hd'' s'' :=
  IsWeaklyFunctorial.comp hψ hφ

/-- **Functoriality along the identity** holds, with `Π = π`, if the subgroups `K_v` are the
integral points of a model of `G` at almost all places and are hyperspecial with commutative Hecke
algebra there, and if inertia acts trivially on the dual group at almost all places. For connected
reductive groups the Hecke algebras are commutative by the Satake isomorphism. For `GL_n` all
conditions hold, see `functorialityW_id_generalLinear`. -/
theorem functorialityW_id {S : Set (HeightOneSpectrum (𝓞 F))} (M : SIntegerModel (𝓞 F) F H S)
    (hS : S.Finite) (hs : ∀ᶠ v in cofinite, (s v).level = M.level v)
    (hyp : ∀ᶠ v in cofinite, IsHyperspecial (M.level v))
    (hcomm : ∀ᶠ v in cofinite, IsMulCommutative ((M.level v).HeckeFunctionAlgebra ℂ))
    (hσ : ∀ᶠ v in cofinite, (weilDegree (v.adicCompletion F)).ker ≤
      (σ.comp ((j v).localWeilMap : _ →* GlobalWeilGroup F)).ker) :
    (LHom.id σ).FunctorialityW hd s hd s := by
  refine isWeaklyFunctorial_id_iff.2 fun c hc ↦ ?_
  obtain ⟨_, _, _, _, h, rfl⟩ := mem_automorphicSphericalSystems_iff.1 hc
  exact h.isIrreducible.eventually_classes_nonempty h.isAdmissible M hS hs hyp hcomm hσ

/-- **The image of a spherical class along a functorial L-homomorphism is semisimple** at almost all
places, because it is the spherical class of an automorphic representation. An admissible
L-homomorphism maps all semisimple classes to semisimple classes; without this, functoriality can
fail. -/
theorem FunctorialityW.eventually_isSemisimple_mapConjClass (h : φ.FunctorialityW hd s hd' s')
    {c : ∀ v : HeightOneSpectrum (𝓞 F), LocalClasses σ
      ((j v).localWeilMap : WeilGroup (v.adicCompletion F) →* GlobalWeilGroup F)
      (weilDegree (v.adicCompletion F)).ker ℂ} (hc : c ∈ d.automorphicSphericalSystems hd s) :
    ∀ᶠ v in cofinite, ∃ hσ hτ hφ, (c v hσ).Nonempty ∧
      ∀ x ∈ c v hσ, ((φ.atPlace hσ hτ hφ).mapConjClass x).IsSemisimple := by
  obtain ⟨_, hd, hcd⟩ := isWeaklyFunctorial_iff.1 (functorialityW_iff.1 h) c hc
  obtain ⟨_, _, _, _, -, rfl⟩ := mem_automorphicSphericalSystems_iff.1 hd
  filter_upwards [isWeakTransfer_iff.1 hcd] with v hv
  obtain ⟨hσ, hτ, hφ, hne, hm⟩ := isLocalTransfer_iff_exists.1 hv
  exact ⟨hσ, hτ, hφ, hne, fun x hx ↦ SphericalParametrization.isSemisimple_of_mem_classes (hm hx)⟩

end Weil

/-! ### The Galois form -/

section Galois

variable {σ : AbsoluteGaloisGroup F →* Aut A} {τ : AbsoluteGaloisGroup F →* Aut A'}
  [Finite σ.range] [Finite τ.range] {φ : LHom σ τ}

/-- **Functoriality for the Galois form of the L-group**: for an L-homomorphism
`φ : H^∨(ℂ) ⋊ Γ_F → G^∨(ℂ) ⋊ Γ_F` it is functoriality for the inflation of `φ` along `W_F → Γ_F`. -/
def FunctorialityΓ (φ : LHom σ τ) (hd : d.HasReductiveCartanDatum)
    (s : GlobalSphericalParametrization H j
      (σ.comp (globalWeilToAbsolute F : GlobalWeilGroup F →* AbsoluteGaloisGroup F)))
    (hd' : d'.HasReductiveCartanDatum)
    (s' : GlobalSphericalParametrization H' j
      (τ.comp (globalWeilToAbsolute F : GlobalWeilGroup F →* AbsoluteGaloisGroup F))) : Prop :=
  (φ.comap (globalWeilToAbsolute F)).FunctorialityW hd s hd' s'

/-- The definition of functoriality for the Galois form. -/
theorem functorialityΓ_iff {s} {s'} : φ.FunctorialityΓ (j := j) hd s hd' s' ↔
    (φ.comap (globalWeilToAbsolute F)).FunctorialityW hd s hd' s' :=
  .rfl

end Galois

/-! ### General linear groups -/

section GeneralLinear

variable {n m : ℕ} {d : AutomorphicData F (coordinateHopfAlgebra F n)}
  {d' : AutomorphicData F (coordinateHopfAlgebra F m)}
  {hd : d.HasReductiveCartanDatum} {hd' : d'.HasReductiveCartanDatum}

/-- **Functoriality along the identity of `GL_n`** holds. -/
theorem functorialityW_id_generalLinear :
    (LHom.id (1 : GlobalWeilGroup F →* Aut (coordinateHopfAlgebra ℂ n))).FunctorialityW (j := j) hd
      (fun v ↦ .generalLinear F n v ..) hd (fun v ↦ .generalLinear F n v ..) := by
  refine isWeaklyFunctorial_id_iff.2 fun c hc ↦ ?_
  obtain ⟨_, _, _, _, h, rfl⟩ := mem_automorphicSphericalSystems_iff.1 hc
  exact SphericalParametrization.eventually_classes_generalLinear_nonempty h.isIrreducible
    h.isAdmissible

/-- **Functoriality for general linear groups is the existence of weak lifts.** For `GL_n`, `GL_m`
and their Satake parameters, functoriality along `φ` holds exactly if for every automorphic
representation `π` of `GL_n(𝔸_F)` there is an automorphic representation `P` of `GL_m(𝔸_F)` such
that `φ` is unramified at almost all places and `P` is a weak lift of `π` along `φ`, for the images
in `W_F` of the arithmetic Frobenius elements. The automorphic representations are written as
quotients of stable submodules of the module of automorphic forms; by
`TauCeti.GKModule.CommutingAction.IsSubquotientOf.exists_isEquivalent_quotient` these are all. -/
theorem functorialityW_generalLinear_iff
    {φ : LHom (1 : GlobalWeilGroup F →* Aut (coordinateHopfAlgebra ℂ n))
      (1 : GlobalWeilGroup F →* Aut (coordinateHopfAlgebra ℂ m))} :
    let X := automorphicFormsAction hd d.groupHeight
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 F) F (coordinateHopfAlgebra F n))
    let Y := automorphicFormsAction hd' d'.groupHeight
      (rationalSubgroupOfInfinitePlacesFinite (𝓞 F) F (coordinateHopfAlgebra F m))
    φ.FunctorialityW (j := j) hd (fun v ↦ .generalLinear F n v ..) hd'
        (fun v ↦ .generalLinear F m v ..) ↔
      ∀ U (hU : X.IsStable U) T (hT : (X.submodule U hU).IsStable T),
        ((X.submodule U hU).quotient T hT).IsIrreducibleAdmissibleSubquotientOf X →
        ∃ U', ∃ (hU' : Y.IsStable U'), ∃ T', ∃ (hT' : (Y.submodule U' hU').IsStable T'),
          ((Y.submodule U' hU').quotient T' hT').IsIrreducibleAdmissibleSubquotientOf Y ∧
          (∀ᶠ v in cofinite, (weilDegree (v.adicCompletion F)).ker ≤
            (φ.comap (j v).localWeilMap).cocycle.ker) ∧
          φ.IsWeakLift
            (fun v ↦ (j v).localWeilMap '' {w | IsArithFrobeniusLift _ (weilToAbsolute _ w)})
            (((X.submodule U hU).quotient T hT).ρ.comp
              ((pointsMulEquiv (R := F) (A := FiniteAdeleRing (𝓞 F) F) n).symm :
                GL (Fin n) (FiniteAdeleRing (𝓞 F) F) →*
                  FiniteAdelicPoints (𝓞 F) F (coordinateHopfAlgebra F n)))
            (((Y.submodule U' hU').quotient T' hT').ρ.comp
              ((pointsMulEquiv (R := F) (A := FiniteAdeleRing (𝓞 F) F) m).symm :
                GL (Fin m) (FiniteAdeleRing (𝓞 F) F) →*
                  FiniteAdelicPoints (𝓞 F) F (coordinateHopfAlgebra F m))) := by
  intro X Y
  simp only [← mk_eq_weilFrobenius_iff, ← isWeakTransfer_satakeClasses_iff,
    ← SphericalParametrization.classes_generalLinear_eq_satakeClasses]
  rw [functorialityW_iff, isWeaklyFunctorial_iff]
  constructor
  · intro h U hU T hT hX
    obtain ⟨_, hc, hXY⟩ := h _ (mem_automorphicSphericalSystems_iff.2 ⟨U, hU, T, hT, hX, rfl⟩)
    obtain ⟨U', hU', T', hT', hY, rfl⟩ := mem_automorphicSphericalSystems_iff.1 hc
    exact ⟨U', hU', T', hT', hY, hXY⟩
  · intro h c hc
    obtain ⟨U, hU, T, hT, hX, rfl⟩ := mem_automorphicSphericalSystems_iff.1 hc
    obtain ⟨U', hU', T', hT', hY, hXY⟩ := h U hU T hT hX
    exact ⟨_, mem_automorphicSphericalSystems_iff.2 ⟨U', hU', T', hT', hY, rfl⟩, hXY⟩

end GeneralLinear

end Langlands.LHom

end TauCeti
