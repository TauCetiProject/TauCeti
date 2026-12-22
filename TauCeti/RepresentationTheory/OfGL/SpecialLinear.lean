/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.Data.ZMod.Defs
public import TauCeti.RepresentationTheory.OfGL

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# The trace-zero adjoint representation of the special linear group

For a commutative ring `A`, the special linear group `SL(n, A)` acts by conjugation on the
trace-zero `n × n` matrices through `Matrix.SpecialLinearGroup.toGL`. This is the trace-zero
adjoint representation `ad⁰ = TauCeti.adZeroRepresentation Matrix.SpecialLinearGroup.toGL`, the
coefficient module of the cohomology groups `Hⁱ(SL(2, k), ad⁰)` met in the deformation theory of
two-dimensional residual representations with image `SL(2, k)`.

The centre of `SL(n, A)` consists of scalar matrices and therefore acts trivially
(`TauCeti.adZeroRepresentation_eq_one_of_mem_center`), so `ad⁰` factors through `PSL(n, A)` by
`Representation.ofQuotient`; in even rank `-g` acts as `g`.

In rank two, write `U = [[1, 1], [0, 1]]` and `e = [[0, 1], [0, 0]]`. For `X = [[x, y], [z, -x]]`,

```text
U X - X U = [[z, -2x], [0, -z]],     Uᵀ X - X Uᵀ = [[-y, 0], [2x, y]],
```

so when `2` is a non-zero-divisor of `A` the trace-zero matrices fixed by `U` are the multiples
of `e`, and a trace-zero matrix fixed by both `U` and its transpose is zero. Hence
`H⁰(SL(2, A), ad⁰) = 0` whenever `2` is a non-zero-divisor, for instance over every field of
characteristic other than two, finite or not, `𝔽₅` included. The hypothesis cannot be dropped:
if `2 a = 0` with `a ≠ 0` then the scalar matrix `a` has trace zero and is fixed by every
element, so the invariants vanish exactly when `2` is a non-zero-divisor.

The statements about `U` and `Uᵀ` are made for any homomorphism `ρ : G →* GL(2, A)` whose image
contains them, such as `SL(2, 𝔽₅)` acting on trace-zero matrices over an extension of `𝔽₅`.

## Main results

* `TauCeti.isTrivial_adZeroRepresentation_toGL_comp_center`: the centre of `SL(n, A)` acts
  trivially on `ad⁰`, which therefore factors through `PSL(n, A)`.
* `TauCeti.adZeroRepresentation_toGL_neg`: in even rank, `-g` acts on `ad⁰` as `g`.
* `TauCeti.adZeroRepresentation_apply_eq_self_iff_of_upperUnipotent`: if `ρ u = U` and `2` is a
  non-zero-divisor, the trace-zero matrices fixed by `u` are the multiples of `e`.
* `TauCeti.invariants_adZeroRepresentation_eq_bot`: if `U` and `Uᵀ` lie in the image of `ρ` and
  `2` is a non-zero-divisor, `ad⁰ ρ` has no nonzero invariants.
* `TauCeti.invariants_adZeroRepresentation_eq_bot_of_innerAut_map`: the same conclusion when the
  image contains conjugates of `U` and `Uᵀ` only after an injective change of coefficients, for
  instance when it is conjugate to `SL(2, 𝔽_p)` over an algebraic closure.
* `TauCeti.natCard_range_eq_of_range_eq_mapGL`: if the image of `ρ` is conjugate to
  `SL(2, 𝔽_p)` after an injective change of coefficients, it has `|SL(2, 𝔽_p)|` elements.
* `TauCeti.invariants_adZeroRepresentation_eq_bot_of_range_eq_mapGL`: for odd `p`, `ad⁰ ρ` then
  has no nonzero invariants.
* `TauCeti.invariants_adZeroRepresentation_toGL_eq_bot_iff`: `ad⁰` of `SL(2, A)` has no nonzero
  invariants exactly when `2` is a non-zero-divisor of `A`.
* `TauCeti.subsingleton_H0_adZeroRepresentation_toGL`: `H⁰(SL(2, A), ad⁰) = 0` when `2` is a
  non-zero-divisor.

## References

* CaptainSude (pseudonymous), *Every elliptic curve over a CM number field is modular*, GitHub
  release v1.0.0, 2026: Lemma 3.1 and its proof (the action of `Ad(U)` on the basis
  `e, h, f`) and the proof of Lemma 3.3 (the vanishing of `H⁰(SL(2, 𝔽₅), ad⁰)`).
-/

public section

open Matrix Representation

open scoped MatrixGroups nonZeroDivisors

namespace TauCeti

section Center

variable {A n : Type*} [CommRing A] [Fintype n] [DecidableEq n]

/-- The centre of `SL(n, A)` acts trivially on the trace-zero adjoint representation, which
therefore descends to `PSL(n, A)` by `Representation.ofQuotient`. -/
instance isTrivial_adZeroRepresentation_toGL_comp_center :
    IsTrivial ((adZeroRepresentation (SpecialLinearGroup.toGL (n := n) (R := A))).comp
      (Subgroup.center (SpecialLinearGroup n A)).subtype) where
  out g := adZeroRepresentation_eq_one_of_mem_center _
    ((SpecialLinearGroup.toGL_mem_center_iff _).2 g.property)

/-- In even rank, `-g ∈ SL(n, A)` acts on trace-zero matrices as `g` does: the central element
`-1` acts trivially. -/
@[simp]
theorem adZeroRepresentation_toGL_neg [Fact (Even (Fintype.card n))]
    (g : SpecialLinearGroup n A) :
    adZeroRepresentation SpecialLinearGroup.toGL (-g) =
      adZeroRepresentation SpecialLinearGroup.toGL g := by
  have h : (-1 : SpecialLinearGroup n A) ∈ Subgroup.center (SpecialLinearGroup n A) :=
    Subgroup.mem_center_iff.2 fun x ↦ by rw [mul_neg_one, neg_one_mul]
  rw [← neg_one_mul, map_mul, adZeroRepresentation_eq_one_of_mem_center _
    ((SpecialLinearGroup.toGL_mem_center_iff _).2 h), one_mul]

end Center

section RankTwo

variable {A : Type*} [CommRing A]

/-- If `ρ u = [[1, 1], [0, 1]]` and `2` is a non-zero-divisor, the trace-zero matrices fixed
by `u` are the multiples of `[[0, 1], [0, 0]]`. -/
theorem adZeroRepresentation_apply_eq_self_iff_of_upperUnipotent {G : Type*} [Monoid G]
    (ρ : G →* GL (Fin 2) A) {u : G} (hu : (ρ u : Matrix (Fin 2) (Fin 2) A) = !![1, 1; 0, 1])
    (h2 : (2 : A) ∈ A⁰) (X : LinearMap.ker (traceLinearMap (Fin 2) A A)) :
    adZeroRepresentation ρ u X = X ↔
      ∃ c : A, (X : Matrix (Fin 2) (Fin 2) A) = !![0, c; 0, 0] := by
  have htr : trace (X : Matrix (Fin 2) (Fin 2) A) = 0 := X.property
  rw [adZeroRepresentation_apply_eq_self_iff, hu, Commute, SemiconjBy]
  obtain ⟨a, b, c, d, hX⟩ : ∃ a b c d : A, (X : Matrix (Fin 2) (Fin 2) A) = !![a, b; c, d] :=
    ⟨_, _, _, _, eta_fin_two _⟩
  rw [hX, trace_fin_two_of] at htr
  rw [hX]
  constructor
  · intro h
    have hc : c = 0 := by simpa using congrFun₂ h 0 0
    have h01 : b + d = a + b := by simpa using congrFun₂ h 0 1
    have ha : a = 0 := (mem_nonZeroDivisors_iff_right.1 h2) a (by linear_combination htr - h01)
    subst ha
    refine ⟨b, ?_⟩
    have hd : d = 0 := by linear_combination htr
    rw [hc, hd]
  · rintro ⟨y, hy⟩
    rw [hy]
    simp

/-- If the image of `ρ` contains `[[1, 1], [0, 1]]` and its transpose `[[1, 0], [1, 1]]`, and `2`
is a non-zero-divisor, the trace-zero adjoint representation `ad⁰ ρ` has no nonzero
invariants. -/
theorem invariants_adZeroRepresentation_eq_bot {G : Type*} [Group G] (ρ : G →* GL (Fin 2) A)
    {u v : G} (hu : (ρ u : Matrix (Fin 2) (Fin 2) A) = !![1, 1; 0, 1])
    (hv : (ρ v : Matrix (Fin 2) (Fin 2) A) = !![1, 0; 1, 1]) (h2 : (2 : A) ∈ A⁰) :
    (adZeroRepresentation ρ).invariants = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun X hX ↦ ?_
  rw [mem_invariants] at hX
  -- fixed by `u`, the matrix `X` is `[[0, b], [0, 0]]`; commuting with `ρ v` then forces `b = 0`
  obtain ⟨b, hb⟩ := (adZeroRepresentation_apply_eq_self_iff_of_upperUnipotent ρ hu h2 X).1 (hX u)
  have h := (adZeroRepresentation_apply_eq_self_iff ρ v X).1 (hX v)
  rw [hv, hb, Commute, SemiconjBy] at h
  have h00 : 0 = b := by simpa using congrFun₂ h 0 0
  refine Subtype.ext ?_
  rw [hb, ← h00]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Let `f : A →+* B` be injective and `Q ∈ GL(2, B)`. If conjugation by `Q` carries the images
under `f` of `ρ u` and `ρ v` to `[[1, 1], [0, 1]]` and `[[1, 0], [1, 1]]`, and `2` is a
non-zero-divisor of `B`, then `ad⁰ ρ` has no nonzero invariants. -/
theorem invariants_adZeroRepresentation_eq_bot_of_innerAut_map {B : Type*} [CommRing B]
    {G : Type*} [Group G] (ρ : G →* GL (Fin 2) A) {f : A →+* B} (hf : Function.Injective f)
    (Q : GL (Fin 2) B) {u v : G}
    (hu : GeneralLinearGroup.innerAut Q ((ρ u : Matrix (Fin 2) (Fin 2) A).map f) =
      !![1, 1; 0, 1])
    (hv : GeneralLinearGroup.innerAut Q ((ρ v : Matrix (Fin 2) (Fin 2) A).map f) =
      !![1, 0; 1, 1])
    (h2 : (2 : B) ∈ B⁰) : (adZeroRepresentation ρ).invariants = ⊥ := by
  -- Transport to `g ↦ Q f(ρ g) Q⁻¹`, whose image contains `U` and `Uᵀ`.
  let φ : Matrix (Fin 2) (Fin 2) A →+* Matrix (Fin 2) (Fin 2) B :=
    (GeneralLinearGroup.innerAut Q : Matrix (Fin 2) (Fin 2) B →+* Matrix (Fin 2) (Fin 2) B).comp
      f.mapMatrix
  let ρ' : G →* GL (Fin 2) B := (MulAut.conj Q).toMonoidHom.comp ((GeneralLinearGroup.map f).comp ρ)
  have hρ' (g : G) : (ρ' g : Matrix (Fin 2) (Fin 2) B) = φ (ρ g) := by
    simp [ρ', φ, GeneralLinearGroup.innerAut_apply]
  have hbot := invariants_adZeroRepresentation_eq_bot ρ' ((hρ' u).trans hu) ((hρ' v).trans hv) h2
  refine (Submodule.eq_bot_iff _).2 fun X hX ↦ ?_
  rw [mem_invariants] at hX
  have hY : trace (φ X) = 0 := by
    have hX0 : trace (X : Matrix (Fin 2) (Fin 2) A) = 0 := X.property
    rw [RingHom.comp_apply, RingHom.mapMatrix_apply, RingHom.coe_coe,
      GeneralLinearGroup.trace_innerAut, ← AddMonoidHom.map_trace, hX0, map_zero]
  have hmem : (⟨φ X, hY⟩ : LinearMap.ker (traceLinearMap (Fin 2) B B)) ∈
      (adZeroRepresentation ρ').invariants := by
    refine (mem_invariants _ _).2 fun g ↦ (adZeroRepresentation_apply_eq_self_iff _ _ _).2 ?_
    rw [hρ']
    exact ((adZeroRepresentation_apply_eq_self_iff ρ g X).1 (hX g)).map φ
  rw [hbot, Submodule.mem_bot, Subtype.ext_iff] at hmem
  have hφ : Function.Injective φ :=
    (GeneralLinearGroup.innerAut Q).injective.comp (Matrix.map_injective hf)
  exact Subtype.ext (hφ (by simpa using hmem))

/-- The trace-zero adjoint representation of `SL(2, A)` has no nonzero invariants exactly when
`2` is a non-zero-divisor of `A`. In particular `H⁰(SL(2, k), ad⁰) = 0` for every field `k` of
characteristic other than two, while in characteristic two the identity matrix is a nonzero
invariant. -/
theorem invariants_adZeroRepresentation_toGL_eq_bot_iff :
    (adZeroRepresentation (SpecialLinearGroup.toGL (n := Fin 2) (R := A))).invariants = ⊥ ↔
      (2 : A) ∈ A⁰ := by
  refine ⟨fun h ↦ mem_nonZeroDivisors_iff_right.2 fun a ha ↦ ?_, fun h2 ↦
    invariants_adZeroRepresentation_eq_bot _ (u := ⟨!![1, 1; 0, 1], by simp⟩)
      (v := ⟨!![1, 0; 1, 1], by simp⟩) (SpecialLinearGroup.coe_GL_coe_matrix _)
      (SpecialLinearGroup.coe_GL_coe_matrix _) h2⟩
  -- if `a * 2 = 0`, the scalar matrix `a` has trace zero and is fixed by every element
  have hmem :
      a • (1 : Matrix (Fin 2) (Fin 2) A) ∈ LinearMap.ker (traceLinearMap (Fin 2) A A) := by
    simpa [trace_smul] using ha
  have hinv : (⟨_, hmem⟩ : LinearMap.ker (traceLinearMap (Fin 2) A A)) ∈
      (adZeroRepresentation (SpecialLinearGroup.toGL (n := Fin 2) (R := A))).invariants :=
    (mem_invariants _ _).2 fun g ↦ Subtype.ext (by simp)
  rw [h, Submodule.mem_bot] at hinv
  simpa using congrFun₂ (congrArg Subtype.val hinv) 0 0

/-- `H⁰(SL(2, A), ad⁰) = 0` when `2` is a non-zero-divisor of `A`. -/
theorem subsingleton_H0_adZeroRepresentation_toGL (h2 : (2 : A) ∈ A⁰) :
    Subsingleton (groupCohomology.H0
      (Rep.of (adZeroRepresentation (SpecialLinearGroup.toGL (n := Fin 2) (R := A))))) := by
  refine (groupCohomology.H0Iso _).toLinearEquiv.toEquiv.subsingleton_congr.2 ?_
  rw [Rep.of_ρ, invariants_adZeroRepresentation_toGL_eq_bot_iff.2 h2]
  infer_instance

end RankTwo

section RangeEqMapGL

/-! ### Representations whose image is conjugate to `SL(2, 𝔽_p)` -/

variable {k G : Type*} [CommRing k] [Group G] {p : ℕ}
  {K : Type*} [CommRing K] [Algebra (ZMod p) K] (ρ : G →* GL (Fin 2) k) {f : k →+* K}
  (Q : GL (Fin 2) K)

/-- Conjugating by `Q` after the change of coefficients `f` acts on matrices by
`X ↦ Q f(X) Q⁻¹`. -/
private theorem coe_conj_map (g : GL (Fin 2) k) :
    ((MulAut.conj Q).toMonoidHom.comp (GeneralLinearGroup.map f) g : Matrix (Fin 2) (Fin 2) K) =
      GeneralLinearGroup.innerAut Q ((g : Matrix (Fin 2) (Fin 2) k).map f) := by
  simp [GeneralLinearGroup.innerAut_apply]

variable {ρ Q}

/-- If the image of `ρ`, after `f` and conjugation by `Q`, is `SL(2, 𝔽_p)`, then every matrix of
`SL(2, 𝔽_p)` is of the form `Q f(ρ g) Q⁻¹`. -/
private theorem exists_innerAut_map_eq_of_range_eq_mapGL
    (hρ : ((MulAut.conj Q).toMonoidHom.comp ((GeneralLinearGroup.map f).comp ρ)).range =
      (SpecialLinearGroup.mapGL K : SL(2, ZMod p) →* GL (Fin 2) K).range) (s : SL(2, ZMod p)) :
    ∃ g, GeneralLinearGroup.innerAut Q ((ρ g : Matrix (Fin 2) (Fin 2) k).map f) =
      (s : Matrix (Fin 2) (Fin 2) (ZMod p)).map (algebraMap (ZMod p) K) := by
  obtain ⟨g, hg⟩ : SpecialLinearGroup.mapGL K s ∈
      ((MulAut.conj Q).toMonoidHom.comp ((GeneralLinearGroup.map f).comp ρ)).range :=
    hρ ▸ ⟨s, rfl⟩
  refine ⟨g, (coe_conj_map Q (ρ g)).symm.trans ?_⟩
  rw [← MonoidHom.comp_assoc, MonoidHom.comp_apply] at hg
  exact (congrArg Units.val hg).trans (SpecialLinearGroup.mapGL_coe_matrix s)

/-- **An image conjugate to `SL(2, 𝔽_p)` has its order.** If `f : k →+* K` is injective, `K` is a
nontrivial `𝔽_p`-algebra and the image of `ρ`, after `f` and conjugation by `Q`, is
`SL(2, 𝔽_p)`, then the image of `ρ` has `|SL(2, 𝔽_p)|` elements. -/
theorem natCard_range_eq_of_range_eq_mapGL [Fact p.Prime] [Nontrivial K] (hf : Function.Injective f)
    (hρ : ((MulAut.conj Q).toMonoidHom.comp ((GeneralLinearGroup.map f).comp ρ)).range =
      (SpecialLinearGroup.mapGL K : SL(2, ZMod p) →* GL (Fin 2) K).range) :
    Nat.card ρ.range = Nat.card SL(2, ZMod p) := by
  have hφ : Function.Injective ((MulAut.conj Q).toMonoidHom.comp (GeneralLinearGroup.map f)) :=
    fun g h hgh ↦ by
      have := congrArg (fun y : GL (Fin 2) K ↦ (y : Matrix (Fin 2) (Fin 2) K)) hgh
      simp only [coe_conj_map] at this
      exact Units.ext (Matrix.map_injective hf ((GeneralLinearGroup.innerAut Q).injective this))
  have : FaithfulSMul (ZMod p) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap (ZMod p) K).injective
  rw [← Subgroup.card_map_of_injective hφ, ← MonoidHom.range_comp, MonoidHom.comp_assoc, hρ,
    ← Nat.card_congr (MonoidHom.ofInjective SpecialLinearGroup.mapGL_injective).toEquiv]

/-- `2` is a non-zero-divisor of every algebra over `𝔽_p` for an odd prime `p`. -/
private theorem two_mem_nonZeroDivisors [Fact p.Prime] (hp2 : p ≠ 2) : (2 : K) ∈ K⁰ := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 hdvd)
  have hu : IsUnit (algebraMap (ZMod p) K 2) := (Ne.isUnit h2).map _
  rw [map_ofNat] at hu
  exact hu.mem_nonZeroDivisors

/-- **An image conjugate to `SL(2, 𝔽_p)` fixes no trace-zero matrix.** Let `p` be an odd prime.
If `f : k →+* K` is injective and the image of `ρ`, after `f` and conjugation by `Q`, is
`SL(2, 𝔽_p)`, then `ad⁰ ρ` has no nonzero invariants. -/
theorem invariants_adZeroRepresentation_eq_bot_of_range_eq_mapGL [Fact p.Prime] (hp2 : p ≠ 2)
    (hf : Function.Injective f)
    (hρ : ((MulAut.conj Q).toMonoidHom.comp ((GeneralLinearGroup.map f).comp ρ)).range =
      (SpecialLinearGroup.mapGL K : SL(2, ZMod p) →* GL (Fin 2) K).range) :
    (adZeroRepresentation ρ).invariants = ⊥ := by
  -- The conjugated image contains `U = [[1, 1], [0, 1]]` and its transpose.
  obtain ⟨u, hu⟩ := exists_innerAut_map_eq_of_range_eq_mapGL hρ ⟨!![1, 1; 0, 1], by simp⟩
  obtain ⟨v, hv⟩ := exists_innerAut_map_eq_of_range_eq_mapGL hρ ⟨!![1, 0; 1, 1], by simp⟩
  exact invariants_adZeroRepresentation_eq_bot_of_innerAut_map ρ hf Q
    (hu.trans (by ext i j; fin_cases i <;> fin_cases j <;> simp))
    (hv.trans (by ext i j; fin_cases i <;> fin_cases j <;> simp)) (two_mem_nonZeroDivisors hp2)

end RangeEqMapGL

end TauCeti
