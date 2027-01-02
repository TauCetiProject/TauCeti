/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LHom.WeakTransfer.JointModule
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.Automorphic
import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.IdentityComponent

/-!
# Weak functoriality between general linear groups over a number field

Let `F` be a number field with Weil group `W_F`. The group `W_F` acts trivially on the dual group
`GL_n(ℂ)` of `GL_n`. Let `φ : GL_n(ℂ) × W_F → GL_m(ℂ) × W_F` be an admissible L-homomorphism. The
principle of functoriality of Langlands, in its weak form, asserts for `GL_n`, `GL_m` and `φ` that
for every automorphic representation `π` of `GL_n(𝔸_F)` there is an automorphic representation `Π`
of `GL_m(𝔸_F)` such that at almost all finite places `v` the following holds: `π` and `Π` are
spherical at `v`, the restriction `φ_v` of `φ` to `v` is unramified, and `c_v(Π) = φ_v(c_v(π))` for
the Satake classes `c_v` (`TauCeti.AdelicPoints.AutomorphicData.automorphicSatakeSystems`). This
file states the principle as a proposition, `TauCeti.Langlands.LHom.GLFunctorialityW`. It is a
definition and not a theorem: the principle is a conjecture.

For other reductive groups the statement needs the spherical parameters that come from the Satake
isomorphism. They are not treated here. For `GL_n` the class `c_v(π)` is the class of `(t, Fr_v)`,
where `t` is the semisimple matrix given by the eigenvalues of the Hecke operators on the
`GL_n(𝒪_v)`-fixed vectors, in the unitary normalization (`Representation.HasSatakeParameter`), and
`Fr_v` is the arithmetic Frobenius element.

The data of the statement are the following.

* At every finite place `v` an embedding `j v` of the separable closure of `F` in that of `F_v`. It
  determines the local Weil map `W_{F_v} → W_F`. The statement does not depend on it
  (`TauCeti.Langlands.LHom.glFunctorialityW_localEmbeddings_iff`).
* For both groups, automorphic data `d` (`TauCeti.AdelicPoints.AutomorphicData`). They define the
  automorphic forms.
* For both groups, the hypothesis `TauCeti.AdelicPoints.AutomorphicData.HasReductiveCartanDatum`:
  the maximal compact subgroup `K_∞` of `GL_n(F_∞)` chosen in `d` is the fixed subgroup of a
  reductive Cartan datum. Under this hypothesis the automorphic forms are a module for the Lie
  algebra. It is not proved here that data `d` with this property exist for `GL_n`, so every
  statement about automorphic representations in this file takes it as a hypothesis.

The maximal compact subgroup at a finite place `v` is `GL_n(𝒪_v)`. The integral model that is part
of `d` has the same integral points at almost all places
(`TauCeti.IntegralModel.SIntegerModel.eventually_level_eq`), and the statement only concerns almost
all places.

## Main definitions

* `TauCeti.Langlands.LHom.GLFunctorialityW`, `TauCeti.Langlands.LHom.GLFunctorialityΓ`: weak
  functoriality between general linear groups, for the Weil form and the Galois form of the L-group.

## Main results

* `TauCeti.Langlands.LHom.glFunctorialityW_smul_iff` and
  `TauCeti.Langlands.LHom.glFunctorialityW_localEmbeddings_iff`: functoriality depends only on
  the equivalence class of `φ`, and it does not depend on the embeddings `j v`.
* `TauCeti.Langlands.LHom.glFunctorialityW_id`: functoriality along the identity.
* `TauCeti.Langlands.LHom.GLFunctorialityW.comp`: functoriality along composites.
* `TauCeti.Langlands.LHom.GLFunctorialityW.eventually_isSemisimple_mapConjClass`: if functoriality
  holds along `φ`, then `φ_v(c_v(π))` is semisimple at almost all places. This is why `φ` has to be
  admissible.
* `TauCeti.Langlands.LHom.glFunctorialityW_iff_forall_exists_isWeakLift`: functoriality is the
  existence of weak lifts in the sense of `TauCeti.Langlands.LHom.IsWeakLift`.
* `TauCeti.Langlands.LHom.glFunctorialityΓ_smul_iff`,
  `TauCeti.Langlands.LHom.glFunctorialityΓ_localEmbeddings_iff`,
  `TauCeti.Langlands.LHom.glFunctorialityΓ_id`, `TauCeti.Langlands.LHom.GLFunctorialityΓ.comp`,
  `TauCeti.Langlands.LHom.GLFunctorialityΓ.eventually_isSemisimple_mapConjClass` and
  `TauCeti.Langlands.LHom.glFunctorialityΓ_iff_forall_exists_isWeakLift`: the same results for the
  Galois form.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§15 and 17.
* J. Arthur, *The principle of functoriality*, Bull. Amer. Math. Soc. 40 (2003), §4.
* R. P. Langlands, *On the notion of an automorphic representation*, Proc. Sympos. Pure Math. 33,
  Part 1 (1979).
-/

public section

noncomputable section

open CategoryTheory Filter IsDedekindDomain NumberField TauCeti.AdelicPoints
  TauCeti.AdelicPoints.AutomorphicData TauCeti.ClassFieldTheory
open scoped SemidirectProduct
open TauCeti.GeneralLinear (coordinateHopfAlgebra)

namespace TauCeti.Langlands.LHom

open PointTopology

variable {F : Type} [Field F] [NumberField F] {n m k : ℕ}

variable {d : AutomorphicData F (coordinateHopfAlgebra F n)}
  {d' : AutomorphicData F (coordinateHopfAlgebra F m)}
  {d'' : AutomorphicData F (coordinateHopfAlgebra F k)}
  {hd : d.HasReductiveCartanDatum} {hd' : d'.HasReductiveCartanDatum}
  {hd'' : d''.HasReductiveCartanDatum}
  {j j' : ∀ v : HeightOneSpectrum (𝓞 F),
    SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)}

/-! ### The Weil form -/

section Weil

/-- **Langlands' principle of functoriality between general linear groups, in its weak form**, for
an L-homomorphism `φ : GL_n(ℂ) × W_F → GL_m(ℂ) × W_F`: for every automorphic representation `π` of
`GL_n(𝔸_F)` there is an automorphic representation `Π` of `GL_m(𝔸_F)` such that at almost all finite
places `v` there are Satake classes `c_v(π)` and `c_v(Π)`, the restriction of `φ` to `v` is
unramified, and `c_v(Π) = φ_v(c_v(π))`. This is a definition. It is a conjecture of Langlands for
admissible `φ`. -/
def GLFunctorialityW (φ : LHom (1 : GlobalWeilGroup F →* Aut (coordinateHopfAlgebra ℂ n))
      (1 : GlobalWeilGroup F →* Aut (coordinateHopfAlgebra ℂ m)))
    (hd : d.HasReductiveCartanDatum) (hd' : d'.HasReductiveCartanDatum)
    (j : ∀ v : HeightOneSpectrum (𝓞 F),
      SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)) : Prop :=
  φ.IsWeaklyFunctorial (fun v ↦ (j v).localWeilMap) (fun v ↦ (weilDegree (v.adicCompletion F)).ker)
    (d.automorphicSatakeSystems hd j) (d'.automorphicSatakeSystems hd' j)

variable {φ : LHom (1 : GlobalWeilGroup F →* Aut (coordinateHopfAlgebra ℂ n))
    (1 : GlobalWeilGroup F →* Aut (coordinateHopfAlgebra ℂ m))}
  {ψ : LHom (1 : GlobalWeilGroup F →* Aut (coordinateHopfAlgebra ℂ m))
    (1 : GlobalWeilGroup F →* Aut (coordinateHopfAlgebra ℂ k))}

/-- The definition of functoriality. -/
theorem glFunctorialityW_iff : φ.GLFunctorialityW hd hd' j ↔
    φ.IsWeaklyFunctorial (fun v ↦ (j v).localWeilMap)
      (fun v ↦ (weilDegree (v.adicCompletion F)).ker) (d.automorphicSatakeSystems hd j)
      (d'.automorphicSatakeSystems hd' j) :=
  .rfl

/-- **Functoriality depends only on the equivalence class** of the L-homomorphism. -/
@[simp]
theorem glFunctorialityW_smul_iff (g : WithConv (coordinateHopfAlgebra ℂ m →ₐ[ℂ] ℂ)) :
    (g • φ).GLFunctorialityW hd hd' j ↔ φ.GLFunctorialityW hd hd' j := by
  rw [glFunctorialityW_iff, glFunctorialityW_iff, isWeaklyFunctorial_smul_iff]

variable (j j') in
/-- **Functoriality does not depend on the embeddings `j v`** of separable closures, because the
local Weil maps of two embeddings are conjugate by elements of `W_F`. -/
theorem glFunctorialityW_localEmbeddings_iff :
    φ.GLFunctorialityW hd hd' j ↔ φ.GLFunctorialityW hd hd' j' := by
  have hj (v) : ∃ u : GlobalWeilGroup F,
      ∀ w, (j' v).localWeilMap w = u * (j v).localWeilMap w * u⁻¹ := by
    obtain ⟨σ, hσ⟩ := (j' v).exists_comp_eq_of_normal (j v)
    obtain ⟨z, rfl⟩ := globalWeilToAbsolute_surjective F σ
    exact (AlgHom.exists_localWeilMap_eq_conj z fun x ↦ by simp [← hσ]).imp fun _ ↦ And.right
  choose u hu using hj
  rw [glFunctorialityW_iff, glFunctorialityW_iff, ← isWeaklyFunctorial_conj_iff hu,
    ← conj_automorphicSatakeSystems hd hu, ← conj_automorphicSatakeSystems hd' hu]

/-- **Functoriality along composites**: functoriality along `φ` and along `ψ` implies functoriality
along `ψ ∘ φ`. -/
theorem GLFunctorialityW.comp (hψ : ψ.GLFunctorialityW hd' hd'' j)
    (hφ : φ.GLFunctorialityW hd hd' j) : (ψ.comp φ).GLFunctorialityW hd hd'' j :=
  glFunctorialityW_iff.2 <| (glFunctorialityW_iff.1 hψ).comp (glFunctorialityW_iff.1 hφ)

/-- **Functoriality along the identity of `GL_n`** holds, with `Π = π`, because an automorphic
representation is spherical at almost all places. -/
@[simp]
theorem glFunctorialityW_id :
    (LHom.id (1 : GlobalWeilGroup F →* Aut (coordinateHopfAlgebra ℂ n))).GLFunctorialityW
      hd hd j := by
  rw [glFunctorialityW_iff, automorphicSatakeSystems_def]
  exact isWeaklyFunctorial_id_satakeSystems

/-- **The image of a Satake class along a functorial L-homomorphism is semisimple** at almost all
places, because it is the Satake class of an automorphic representation. An admissible
L-homomorphism maps all semisimple classes to semisimple classes; without this, functoriality can
fail. -/
theorem GLFunctorialityW.eventually_isSemisimple_mapConjClass (h : φ.GLFunctorialityW hd hd' j)
    {c : GLLocalClasses n j} (hc : c ∈ d.automorphicSatakeSystems hd j) :
    ∀ᶠ v in cofinite, ∃ hσ hτ hφ, (c v hσ).Nonempty ∧
      ∀ x ∈ c v hσ, ((φ.atPlace hσ hτ hφ).mapConjClass x).IsSemisimple := by
  rw [glFunctorialityW_iff, automorphicSatakeSystems_def (d := d')] at h
  exact h.eventually_isSemisimple_mapConjClass hc

/-- **Functoriality for general linear groups is the existence of weak lifts.** It holds along `φ`
exactly if for every automorphic representation `π` of `GL_n(𝔸_F)` there is an automorphic
representation `P` of `GL_m(𝔸_F)` such that `φ` is unramified at almost all places and `P` is a weak
lift of `π` along `φ`, for the images in `W_F` of the arithmetic Frobenius elements. The automorphic
representations are written as quotients of stable submodules of the module of automorphic forms; by
`TauCeti.GKModule.CommutingAction.IsSubquotientOf.exists_isEquivalent_quotient` these are all. -/
theorem glFunctorialityW_iff_forall_exists_isWeakLift :
    φ.GLFunctorialityW hd hd' j ↔
      ∀ U (hU : (d.automorphicFormsAction hd).IsStable U) T
        (hT : ((d.automorphicFormsAction hd).submodule U hU).IsStable T),
        (((d.automorphicFormsAction hd).submodule U hU).quotient
          T hT).IsIrreducibleAdmissibleSubquotientOf (d.automorphicFormsAction hd) →
        ∃ U', ∃ (hU' : (d'.automorphicFormsAction hd').IsStable U'), ∃ T',
          ∃ (hT' : ((d'.automorphicFormsAction hd').submodule U' hU').IsStable T'),
          (((d'.automorphicFormsAction hd').submodule U' hU').quotient
            T' hT').IsIrreducibleAdmissibleSubquotientOf (d'.automorphicFormsAction hd') ∧
          (∀ᶠ v in cofinite, (weilDegree (v.adicCompletion F)).ker ≤
            (φ.comap (j v).localWeilMap).cocycle.ker) ∧
          φ.IsWeakLift
            (fun v ↦ (j v).localWeilMap '' {w | IsArithFrobeniusLift _ (weilToAbsolute _ w)})
            (((d.automorphicFormsAction hd).submodule U hU).quotient T hT).matrixRepresentation
            (((d'.automorphicFormsAction hd').submodule U' hU').quotient
              T' hT').matrixRepresentation := by
  simp only [← mk_eq_weilFrobenius_iff]
  rw [glFunctorialityW_iff, automorphicSatakeSystems_def, automorphicSatakeSystems_def,
    isWeaklyFunctorial_satakeSystems_iff]

end Weil

/-! ### The Galois form -/

section Galois

/-- **Functoriality for the Galois form of the L-group**: for an L-homomorphism
`φ : GL_n(ℂ) × Γ_F → GL_m(ℂ) × Γ_F` it is functoriality for the inflation of `φ` along `W_F → Γ_F`.
The trivial action of `Γ_F` pulls back to the trivial action of `W_F` by definition. -/
def GLFunctorialityΓ (φ : LHom (1 : AbsoluteGaloisGroup F →* Aut (coordinateHopfAlgebra ℂ n))
      (1 : AbsoluteGaloisGroup F →* Aut (coordinateHopfAlgebra ℂ m)))
    (hd : d.HasReductiveCartanDatum) (hd' : d'.HasReductiveCartanDatum)
    (j : ∀ v : HeightOneSpectrum (𝓞 F),
      SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)) : Prop :=
  GLFunctorialityW (φ.comap (globalWeilToAbsolute F)) hd hd' j

variable {φ : LHom (1 : AbsoluteGaloisGroup F →* Aut (coordinateHopfAlgebra ℂ n))
    (1 : AbsoluteGaloisGroup F →* Aut (coordinateHopfAlgebra ℂ m))}
  {ψ : LHom (1 : AbsoluteGaloisGroup F →* Aut (coordinateHopfAlgebra ℂ m))
    (1 : AbsoluteGaloisGroup F →* Aut (coordinateHopfAlgebra ℂ k))}

/-- The definition of functoriality for the Galois form. -/
theorem glFunctorialityΓ_iff :
    φ.GLFunctorialityΓ hd hd' j ↔
      GLFunctorialityW (φ.comap (globalWeilToAbsolute F)) hd hd' j :=
  .rfl

/-- **Functoriality for the Galois form depends only on the equivalence class** of the
L-homomorphism. -/
@[simp]
theorem glFunctorialityΓ_smul_iff (g : WithConv (coordinateHopfAlgebra ℂ m →ₐ[ℂ] ℂ)) :
    (g • φ).GLFunctorialityΓ hd hd' j ↔ φ.GLFunctorialityΓ hd hd' j := by
  have : SeparatelyContinuousMul (LGroup
      ((1 : AbsoluteGaloisGroup F →* Aut (coordinateHopfAlgebra ℂ m)).comp
        (globalWeilToAbsolute F : GlobalWeilGroup F →* _)) ℂ) := by
    rw [MonoidHom.one_comp]
    infer_instance
  rw [glFunctorialityΓ_iff, glFunctorialityΓ_iff, comap_smul]
  exact glFunctorialityW_smul_iff g

variable (j j') in
/-- **Functoriality for the Galois form does not depend on the embeddings `j v`** of separable
closures. -/
theorem glFunctorialityΓ_localEmbeddings_iff :
    φ.GLFunctorialityΓ hd hd' j ↔ φ.GLFunctorialityΓ hd hd' j' := by
  rw [glFunctorialityΓ_iff, glFunctorialityΓ_iff]
  exact glFunctorialityW_localEmbeddings_iff j j'

/-- **Functoriality for the Galois form along composites.** -/
theorem GLFunctorialityΓ.comp (hψ : ψ.GLFunctorialityΓ hd' hd'' j)
    (hφ : φ.GLFunctorialityΓ hd hd' j) : (ψ.comp φ).GLFunctorialityΓ hd hd'' j := by
  rw [glFunctorialityΓ_iff] at hψ hφ ⊢
  rw [comp_comap]
  exact hψ.comp hφ

/-- **Functoriality for the Galois form along the identity of `GL_n`** holds. -/
@[simp]
theorem glFunctorialityΓ_id :
    (LHom.id (1 : AbsoluteGaloisGroup F →* Aut (coordinateHopfAlgebra ℂ n))).GLFunctorialityΓ
      hd hd j := by
  rw [glFunctorialityΓ_iff, id_comap]
  exact glFunctorialityW_id

/-- **The image of a Satake class along a functorial L-homomorphism for the Galois form is
semisimple** at almost all places. -/
theorem GLFunctorialityΓ.eventually_isSemisimple_mapConjClass (h : φ.GLFunctorialityΓ hd hd' j)
    {c : GLLocalClasses n j} (hc : c ∈ d.automorphicSatakeSystems hd j) :
    ∀ᶠ v in cofinite, ∃ hσ hτ hφ, (c v hσ).Nonempty ∧
      ∀ x ∈ c v hσ, ((atPlace hσ hτ (φ := φ.comap (globalWeilToAbsolute F)) hφ).mapConjClass
        x).IsSemisimple :=
  GLFunctorialityW.eventually_isSemisimple_mapConjClass (glFunctorialityΓ_iff.1 h) hc

/-- **Functoriality for the Galois form is the existence of weak lifts** along `φ`, for the images
in `Γ_F` of the arithmetic Frobenius elements of the local Weil groups, together with the condition
that `φ` is unramified at almost all places. The automorphic representations are written as in
`TauCeti.Langlands.LHom.glFunctorialityW_iff_forall_exists_isWeakLift`. -/
theorem glFunctorialityΓ_iff_forall_exists_isWeakLift :
    φ.GLFunctorialityΓ hd hd' j ↔
      ∀ U (hU : (d.automorphicFormsAction hd).IsStable U) T
        (hT : ((d.automorphicFormsAction hd).submodule U hU).IsStable T),
        (((d.automorphicFormsAction hd).submodule U hU).quotient
          T hT).IsIrreducibleAdmissibleSubquotientOf (d.automorphicFormsAction hd) →
        ∃ U', ∃ (hU' : (d'.automorphicFormsAction hd').IsStable U'), ∃ T',
          ∃ (hT' : ((d'.automorphicFormsAction hd').submodule U' hU').IsStable T'),
          (((d'.automorphicFormsAction hd').submodule U' hU').quotient
            T' hT').IsIrreducibleAdmissibleSubquotientOf (d'.automorphicFormsAction hd') ∧
          (∀ᶠ v in cofinite, (weilDegree (v.adicCompletion F)).ker ≤
            (φ.comap ((globalWeilToAbsolute F).comp (j v).localWeilMap)).cocycle.ker) ∧
          φ.IsWeakLift
            (fun v ↦ (globalWeilToAbsolute F).comp (j v).localWeilMap ''
              {w | IsArithFrobeniusLift _ (weilToAbsolute _ w)})
            (((d.automorphicFormsAction hd).submodule U hU).quotient T hT).matrixRepresentation
            (((d'.automorphicFormsAction hd').submodule U' hU').quotient
              T' hT').matrixRepresentation := by
  rw [glFunctorialityΓ_iff, glFunctorialityW_iff_forall_exists_isWeakLift]
  simp only [isWeakLift_comap_iff, Set.image_image, comap_comap,
    ContinuousMonoidHom.comp_toFun]

end Galois

end TauCeti.Langlands.LHom
