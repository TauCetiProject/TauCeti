/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.DeterminantSatake
public import TauCeti.RepresentationTheory.Langlands.LHom.WeakLift.Product.Basic
import TauCeti.Data.Fintype.Fin

/-!
# Weak lifts of families of Hecke characters

Let `χ i` be finitely many Hecke characters of a number field `K`, as representations of
`GL₁(𝔸ᶠ)`. At almost all places `v` the Satake parameter of `χ i` is its value `χ i (ϖ_v)` at the
prime idele class. So `P` is a weak lift of the family along the direct sum `∏ i, GL₁ → GL_m`
exactly if, at almost all `v` with Frobenius elements, its Satake parameter is the diagonal matrix
of the `χ i (ϖ_v)`, and the product of the `χ i` is a weak lift of the family along the tensor
product `∏ i, GL₁ → GL₁`.

The one-dimensional representation `μ ∘ det` of `GL_{n + 1}` is a weak lift along the direct sum of
the characters `μ ‖·‖ ^ (j - n / 2)` for `0 ≤ j ≤ n`. For `n = 1` these are `μ ‖·‖ ^ (-1 / 2)` and
`μ ‖·‖ ^ (1 / 2)`. This is the description of `μ ∘ det` as the isobaric sum of these characters, as
far as it concerns almost all places.

## Main results

* `TauCeti.Langlands.LHom.isPiWeakLift_blockDiagonal_detRepresentation_iff`: weak lifts of Hecke
  characters along the direct sum.
* `TauCeti.Langlands.LHom.isPiWeakLift_blockDiagonal_mul_normPow_detRepresentation`: the case of
  `μ ∘ det`.
* `TauCeti.Langlands.LHom.isPiWeakLift_kroneckerPi_detRepresentation`: products of Hecke characters.

## References

* R. P. Langlands, *On the notion of an automorphic representation. A supplement to the preceding
  paper*.
-/

public section

open Filter IsDedekindDomain Matrix NumberField TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

namespace TauCeti.Langlands.LHom

variable {K : Type} [Field K] [NumberField K] {W : Type*} [Group W] [TopologicalSpace W] {m : ℕ}
  {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {Φ : HeightOneSpectrum (𝓞 K) → Set W}

/-- **Weak lifts of Hecke characters along the direct sum.** The representation `P` of `GL_m(𝔸ᶠ)`
is a weak lift of the Hecke characters `χ i` along the direct sum exactly if, at almost all places
`v` with Frobenius elements, its Satake parameter is the diagonal matrix of the values of the `χ i`
at the prime idele class, in the order given by the bijection `e`. -/
theorem isPiWeakLift_blockDiagonal_detRepresentation_iff [Fintype ι] [DecidableEq ι]
    {χ : ι → HeckeCharacter K} {e : (Σ _ : ι, Fin 1) ≃ Fin m}
    {P : Representation ℂ (GL (Fin m) (FiniteAdeleRing (𝓞 K) K)) V} :
    (blockDiagonal ℂ W e).IsPiWeakLift Φ (fun i ↦ (χ i).detRepresentation (Fin 1)) P ↔
      ∀ᶠ v in cofinite, (Φ v).Nonempty → P.HasSatakeParameterAt v
        (GeneralLinearGroup.diagonal fun j ↦ χ (e.symm j).1 (primeIdeleClass K v)) := by
  rw [isPiWeakLift_iff_of_eventually <| eventually_all.2 fun i ↦
    eventually_hasSatakeParameterAt_detRepresentation_fin_one (χ i)]
  refine eventually_congr <| .of_forall fun v ↦ ?_
  have h (w : W) : (blockDiagonal ℂ W e).piGeneralLinearHom
      (fun i ↦ GeneralLinearGroup.diagonal fun _ ↦ χ i (primeIdeleClass K v), w) =
        GeneralLinearGroup.diagonal fun j ↦ χ (e.symm j).1 (primeIdeleClass K v) :=
    Units.ext (by ext; simp [blockDiagonal'_diagonal, diagonal_apply])
  simp only [h, Set.Nonempty, forall_exists_index]

/-- **The representation `μ ∘ det` of `GL_{n + 1}` as a weak lift of characters.** It is a weak
lift, along the direct sum, of the Hecke characters `μ ‖·‖ ^ (j - n / 2)` for `0 ≤ j ≤ n`. -/
theorem isPiWeakLift_blockDiagonal_mul_normPow_detRepresentation (μ : HeckeCharacter K) {n : ℕ}
    (e : (Σ _ : Fin (n + 1), Fin 1) ≃ Fin (n + 1)) : (blockDiagonal ℂ W e).IsPiWeakLift Φ
      (fun j ↦ (μ * HeckeCharacter.normPow K (j - n / 2)).detRepresentation (Fin 1))
      (μ.detRepresentation (Fin (n + 1))) := by
  refine isPiWeakLift_blockDiagonal_detRepresentation_iff.2 <|
    μ.eventually_conductorExponent_eq_zero.mono fun v hv _ ↦
      hasSatakeParameterAt_detRepresentation_diagonal_iff.2 ⟨hv, ?_⟩
  have hexp (j : Fin (n + 1)) : -((((n : ℤ) - 2 * j : ℤ) : ℂ) / 2) = j - n / 2 := by
    push_cast
    ring
  rw [heckeSatake_singleton_eq_heckeSatake_map_normPow, heckeSatake_map_degree_one,
    twistString_def, Multiset.map_map, Multiset.map_map, ← Fin.univ_val_map_eq_map_range]
  simp only [Function.comp_def, hexp]
  -- The order of the characters given by `e` does not matter.
  conv_rhs => rw [← Multiset.map_univ_val_equiv (e.symm.trans (Equiv.sigmaUnique _ _))]
  simp only [Multiset.map_map, Function.comp_def, Equiv.trans_apply, Equiv.sigmaUnique_apply]

/-- **Products of Hecke characters are weak lifts along the tensor product**: the Hecke character
`∏ i, χ i` is a weak lift of the family `χ` along the tensor product `∏ i, GL₁ → GL₁`. -/
theorem isPiWeakLift_kroneckerPi_detRepresentation [Fintype ι] [DecidableEq ι]
    (χ : ι → HeckeCharacter K) (e : (ι → Fin 1) ≃ Fin 1) :
    (kroneckerPi ℂ W e).IsPiWeakLift Φ
      (fun i ↦ (χ i).detRepresentation (Fin 1)) ((∏ i, χ i).detRepresentation (Fin 1)) := by
  refine (isPiWeakLift_iff_of_eventually <| eventually_all.2 fun i ↦
    eventually_hasSatakeParameterAt_detRepresentation_fin_one (χ i)).2 ?_
  filter_upwards [eventually_hasSatakeParameterAt_detRepresentation_fin_one (∏ i, χ i)]
    with v hv w _
  convert hv using 1
  refine Units.ext ?_
  ext i j
  simp [Subsingleton.elim i j]

end TauCeti.Langlands.LHom
