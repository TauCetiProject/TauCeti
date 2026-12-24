/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.OfGL

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.MapGL
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.Duality
import TauCeti.RepresentationTheory.Irreducible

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

Over a field in which `2 ≠ 0`, the same computation shows that `ad⁰ ρ` is irreducible: a nonzero
invariant subspace contains `e`, hence `f = [[0, 0], [1, 0]]` and `h = [[1, 0], [0, -1]]`.
Irreducibility descends from `g ↦ Q f(ρ g) Q⁻¹` to `ρ` along a field embedding `f`, so `ad⁰ ρ` is
irreducible whenever a conjugate of the image of `ρ` over an extension contains `SL(2, 𝔽_p)`, for
`p` odd. Finally, for every `g`, the endomorphism `Ad(ρ g) - 1` of `ad⁰` is never surjective in rank
two: the trace-zero part `2 ρ(g) - tr ρ(g)` of `ρ g` is fixed by it.

## Main results

* `TauCeti.isTrivial_adZeroRepresentation_toGL_comp_center`: the centre of `SL(n, A)` acts
  trivially on `ad⁰`, which therefore factors through `PSL(n, A)`.
* `TauCeti.adZeroRepresentation_toGL_neg`: in even rank, `-g` acts on `ad⁰` as `g`.
* `TauCeti.adZeroRepresentation_apply_eq_self_iff_of_upperUnipotent`: if `ρ u = U` and `2` is a
  non-zero-divisor, the trace-zero matrices fixed by `u` are the multiples of `e`.
* `TauCeti.invariants_adZeroRepresentation_eq_bot`: if `U` and `Uᵀ` lie in the image of `ρ` and
  `2` is a non-zero-divisor, `ad⁰ ρ` has no nonzero invariants.
* `TauCeti.invariants_adZeroRepresentation_eq_bot_of_innerAut_map`: the same conclusion when, after
  an injective change of coefficients to a ring in which `2` is a non-zero-divisor, conjugation by
  a single matrix `Q` carries two elements of the image of `ρ` to `U` and `Uᵀ`.
* `TauCeti.invariants_adZeroRepresentation_eq_bot_of_range_mapGL_le`: `ad⁰ ρ` has no nonzero
  invariants if, after such a change of coefficients to an `R`-algebra, a conjugate of the image
  of `ρ` contains that of `SL(2, R)`. For instance, the image of `ρ` may be conjugate to
  `SL(2, 𝔽_p)` over an algebraic closure, for `p` odd.
* `TauCeti.range_adZeroRepresentation_sub_one_ne_top`: over a field, `Ad(ρ g) - 1` is not
  surjective on the trace-zero `2 × 2` matrices.
* `TauCeti.isIrreducible_adZeroRepresentation`: if `U` and `Uᵀ` lie in the image of `ρ` and
  `2 ≠ 0` in the field `k`, then `ad⁰ ρ` is irreducible.
* `TauCeti.isIrreducible_adZeroRepresentation_of_conj_map`: irreducibility of `ad⁰` descends along
  a field embedding followed by a conjugation.
* `TauCeti.isIrreducible_adZeroRepresentation_of_range_mapGL_le`: `ad⁰ ρ` is irreducible if, after
  a field embedding into an `R`-algebra with `2 ≠ 0`, a conjugate of the image of `ρ` contains that
  of `SL(2, R)`.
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

section Field

variable {k G : Type*} [Field k] [Monoid G]

/-- **`Ad(g) - 1` is never surjective on `ad⁰` in rank two.** For every `ρ : G →* GL(2, k)` over a
field and every `g`, the endomorphism `Ad(ρ g) - 1` of the trace-zero `2 × 2` matrices is not
surjective. -/
theorem range_adZeroRepresentation_sub_one_ne_top (ρ : G →* GL (Fin 2) k) (g : G) :
    LinearMap.range (adZeroRepresentation ρ g - 1) ≠ ⊤ := by
  intro h
  -- A surjective endomorphism is injective, so `g` fixes no nonzero trace-zero matrix.
  have hinj := LinearMap.injective_iff_surjective.2 (LinearMap.range_eq_top.1 h)
  have hfix (X : Matrix (Fin 2) (Fin 2) k) (hX : trace X = 0)
      (hc : Commute (ρ g : Matrix (Fin 2) (Fin 2) k) X) : X = 0 := by
    have h0 : (⟨X, hX⟩ : LinearMap.ker (traceLinearMap (Fin 2) k k)) = 0 := hinj <| by
      rw [map_zero, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
      exact (adZeroRepresentation_apply_eq_self_iff ρ g _).2 hc
    exact congrArg Subtype.val h0
  -- `2 ρ(g) - tr ρ(g)` commutes with `ρ g` and has trace zero.
  have h2 := hfix ((2 : k) • (ρ g : Matrix (Fin 2) (Fin 2) k) - scalar (Fin 2) (trace (ρ g).val))
    (by simp [trace_fin_two]; ring)
    (((Commute.refl _).smul_right _).sub_right (scalar_commute _ (Commute.all _) _).symm)
  by_cases h20 : (2 : k) = 0
  · exact one_ne_zero (hfix 1 (by simp [trace_one, h20]) (Commute.one_right _))
  · have hs : (ρ g : Matrix (Fin 2) (Fin 2) k) = scalar (Fin 2) (trace (ρ g).val / 2) := by
      rw [← smul_right_inj h20, sub_eq_zero.1 h2]
      ext i j; fin_cases i <;> fin_cases j <;> simp [h20, mul_div_cancel₀]
    have := congrFun₂ (hfix !![0, 1; 0, 0] (by simp) (hs ▸ scalar_commute _ (Commute.all _) _)) 0 1
    simp at this

/-- **`ad⁰` is irreducible when the image contains `U` and `Uᵀ`.** If the image of
`ρ : G →* GL(2, k)` contains `[[1, 1], [0, 1]]` and its transpose `[[1, 0], [1, 1]]` and `2 ≠ 0`
in the field `k`, then the trace-zero adjoint representation `ad⁰ ρ` is irreducible. -/
theorem isIrreducible_adZeroRepresentation (ρ : G →* GL (Fin 2) k) {u v : G}
    (hu : (ρ u : Matrix (Fin 2) (Fin 2) k) = !![1, 1; 0, 1])
    (hv : (ρ v : Matrix (Fin 2) (Fin 2) k) = !![1, 0; 1, 1]) (h2 : (2 : k) ≠ 0) :
    (adZeroRepresentation ρ).IsIrreducible := by
  -- Coordinates `[[x, y], [z, -x]]` on the trace-zero matrices.
  let T (x y z : k) : LinearMap.ker (traceLinearMap (Fin 2) k k) := ⟨!![x, y; z, -x], by simp⟩
  have hT (X : LinearMap.ker (traceLinearMap (Fin 2) k k)) : ∃ x y z, X = T x y z := by
    have htr : trace X.val = 0 := X.property
    rw [trace_fin_two, add_eq_zero_iff_neg_eq] at htr
    exact ⟨X.val 0 0, X.val 0 1, X.val 1 0, Subtype.ext ((eta_fin_two _).trans (by rw [← htr]))⟩
  have hsmul (c x y z : k) : c • T x y z = T (c * x) (c * y) (c * z) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T]
  have hadd (x y z x' y' z' : k) : T x y z + T x' y' z' = T (x + x') (y + y') (z + z') := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T]; ring
  have : Nontrivial (LinearMap.ker (traceLinearMap (Fin 2) k k)) :=
    nontrivial_ker_traceLinearMap_iff.2 inferInstance
  refine ⟨fun W ↦ or_iff_not_imp_left.2 fun hW ↦ ?_⟩
  -- `Ad(U) - 1` and `Ad(Uᵀ) - 1` preserve `W`; in coordinates they are as follows.
  have hWU {x y z : k} (h : T x y z ∈ W.toSubmodule) : T z (-2 * x - z) 0 ∈ W.toSubmodule := by
    convert sub_mem (W.apply_mem_toSubmodule u h) h using 1
    have hui : ((ρ u)⁻¹ : GL (Fin 2) k).val = !![1, -1; 0, 1] := by
      rw [coe_units_inv, hu, inv_def, adjugate_fin_two_of]; simp
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, adRepresentation_apply, hu, hui]
    ring
  have hWV {x y z : k} (h : T x y z ∈ W.toSubmodule) : T (-y) 0 (2 * x - y) ∈ W.toSubmodule := by
    convert sub_mem (W.apply_mem_toSubmodule v h) h using 1
    have hvi : ((ρ v)⁻¹ : GL (Fin 2) k).val = !![1, 0; -1, 1] := by
      rw [coe_units_inv, hv, inv_def, adjugate_fin_two_of]; simp
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, adRepresentation_apply, hv, hvi]
    ring
  -- `W` contains `e = [[0, 1], [0, 0]]`, then `f = [[0, 0], [1, 0]]` and `h = [[1, 0], [0, -1]]`.
  have he : T 0 1 0 ∈ W.toSubmodule := by
    have key {c : k} (hc : c ≠ 0) (h : T 0 c 0 ∈ W.toSubmodule) : T 0 1 0 ∈ W.toSubmodule := by
      simpa [hsmul, hc] using W.toSubmodule.smul_mem c⁻¹ h
    obtain ⟨X, hX, hX0⟩ := W.toSubmodule.ne_bot_iff.1 fun h ↦
      hW (Subrepresentation.toSubmodule_injective h)
    obtain ⟨x, y, z, rfl⟩ := hT X
    rcases eq_or_ne z 0 with rfl | hz
    · rcases eq_or_ne x 0 with rfl | hx
      · exact key (fun hy ↦ hX0 (by subst hy; ext i j; fin_cases i <;> fin_cases j <;> simp [T])) hX
      · exact key (mul_ne_zero (neg_ne_zero.2 h2) hx) (by simpa using hWU hX)
    · exact key (mul_ne_zero (neg_ne_zero.2 h2) hz) (by simpa using hWU (hWU hX))
  have hf : T 0 0 1 ∈ W.toSubmodule := by
    simpa [hsmul, h2] using W.toSubmodule.smul_mem (-2)⁻¹ (hWV (hWV he))
  have hh : T 1 0 0 ∈ W.toSubmodule := by
    simpa [hadd] using add_mem (hWU hf) he
  refine Subrepresentation.toSubmodule_injective (eq_top_iff.2 fun X _ ↦ ?_)
  obtain ⟨x, y, z, rfl⟩ := hT X
  simpa [hsmul, hadd] using add_mem (add_mem (W.toSubmodule.smul_mem x hh)
    (W.toSubmodule.smul_mem y he)) (W.toSubmodule.smul_mem z hf)

end Field

end RankTwo

section Descent

/-! ### Irreducibility after a change of coefficients and a conjugation -/

/-- **Irreducibility of `ad⁰` descends along field embeddings and conjugation.** Let `f : k →+* K`
be a homomorphism of fields and `Q ∈ GL_n(K)`. If `ad⁰` of `g ↦ Q f(ρ g) Q⁻¹` is irreducible over
`K`, then `ad⁰ ρ` is irreducible over `k`. -/
theorem isIrreducible_adZeroRepresentation_of_conj_map {n k K G : Type*} [Fintype n]
    [DecidableEq n] [Field k] [Field K] [Monoid G] {ρ : G →* GL n k} (f : k →+* K) (Q : GL n K)
    (h : (adZeroRepresentation ((MulAut.conj Q).toMonoidHom.comp
      ((GeneralLinearGroup.map f).comp ρ))).IsIrreducible) :
    (adZeroRepresentation ρ).IsIrreducible := by
  set ρ' := (MulAut.conj Q).toMonoidHom.comp ((GeneralLinearGroup.map f).comp ρ)
  -- `X ↦ Q f(X) Q⁻¹` maps `ad⁰ ρ` injectively and equivariantly into `ad⁰ ρ'`, preserving traces.
  let φ : Matrix n n k →+* Matrix n n K :=
    (GeneralLinearGroup.innerAut Q : Matrix n n K →+* Matrix n n K).comp f.mapMatrix
  have hφ : Function.Injective φ :=
    (GeneralLinearGroup.innerAut Q).injective.comp (Matrix.map_injective f.injective)
  have htr (X : Matrix n n k) : trace (φ X) = f (trace X) := by
    rw [RingHom.comp_apply, RingHom.mapMatrix_apply, RingHom.coe_coe,
      GeneralLinearGroup.trace_innerAut, ← AddMonoidHom.map_trace]
  let ψ (X : LinearMap.ker (traceLinearMap n k k)) : LinearMap.ker (traceLinearMap n K K) :=
    ⟨φ X, (htr X).trans ((congrArg f X.property).trans f.map_zero)⟩
  have hψ (g : G) (X) : adZeroRepresentation ρ' g (ψ X) = ψ (adZeroRepresentation ρ g X) := by
    have h1 (A : GL n k) :
        ((MulAut.conj Q (GeneralLinearGroup.map f A) : GL n K) : Matrix n n K) = φ A := by
      simp [φ, GeneralLinearGroup.innerAut_apply]
    refine Subtype.ext ?_
    simp only [coe_adZeroRepresentation_apply, adRepresentation_apply, ψ, ρ', MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, ← map_inv, h1, map_mul]
  -- `ad⁰ ρ` is nonzero: `n` has two elements, since `ad⁰ ρ'` is nonzero.
  have : Nontrivial (LinearMap.ker (traceLinearMap n k k)) :=
    nontrivial_ker_traceLinearMap_iff.2 (nontrivial_ker_traceLinearMap_iff.1 h.nontrivial)
  refine ⟨fun W ↦ or_iff_not_imp_left.2 fun hW ↦ Subrepresentation.toSubmodule_injective ?_⟩
  obtain ⟨X, hX, hX0⟩ := W.toSubmodule.ne_bot_iff.1 fun h ↦
    hW (Subrepresentation.toSubmodule_injective h)
  by_contra hW1
  -- Otherwise `W` lies in the kernel of a nonzero functional `Y ↦ tr(A Y)`.
  obtain ⟨l, hl0, hl⟩ := W.toSubmodule.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hW1)
  obtain ⟨l', hl'⟩ := l.exists_extend
  obtain ⟨A, hA', -⟩ := LinearMap.existsUnique_trace_mul_eq l'
  have hA (Y : LinearMap.ker (traceLinearMap n k k)) : l Y = trace (A * Y.val) := by
    rw [← hA', ← hl', LinearMap.comp_apply, Submodule.subtype_apply]
  -- The orbit of `ψ X` spans `ad⁰ ρ'` and is killed by `Z ↦ tr(φ(A) Z)`, so `tr(A Y) = 0`.
  have hspan : Submodule.span K (Set.range fun g ↦ adZeroRepresentation ρ' g (ψ X)) ≤
      LinearMap.ker (traceLinearMap n K K ∘ₗ LinearMap.mulLeft K (φ A) ∘ₗ Submodule.subtype _) := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    have := hl (W.apply_mem_toSubmodule g hX)
    rw [LinearMap.mem_ker, hA] at this
    simp only [hψ, SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
      Submodule.subtype_apply, LinearMap.mulLeft_apply, traceLinearMap_apply, ψ]
    rw [← map_mul, htr, this, map_zero]
  rw [IsIrreducible.span_range_apply_eq_top fun h ↦ hX0 (Subtype.ext (hφ (by
    simpa [ψ] using congrArg Subtype.val h)))] at hspan
  refine hl0 (LinearMap.ext fun Y ↦ f.injective ?_)
  have := hspan (Submodule.mem_top (x := ψ Y))
  rw [LinearMap.mem_ker] at this
  simpa [hA, ← htr, ψ] using this

end Descent

section RangeMapGLLE

/-! ### Representations whose image contains a conjugate of `SL(2, R)` -/

/-- **An image containing a conjugate of `SL(2, R)` fixes no nonzero trace-zero matrix.** Let `K` be
an `R`-algebra in which `2` is a non-zero-divisor. If `f : k →+* K` is injective and the image of
`ρ`, after `f` and conjugation by `Q`, contains that of `SL(2, R)`, then `ad⁰ ρ` has no nonzero
invariants. -/
theorem invariants_adZeroRepresentation_eq_bot_of_range_mapGL_le {R K k G : Type*} [CommRing R]
    [CommRing K] [Algebra R K] [CommRing k] [Group G] (h2 : (2 : K) ∈ K⁰)
    {ρ : G →* GL (Fin 2) k} {f : k →+* K} (hf : Function.Injective f) {Q : GL (Fin 2) K}
    (hρ : (SpecialLinearGroup.mapGL K : SL(2, R) →* GL (Fin 2) K).range ≤
      ((MulAut.conj Q).toMonoidHom.comp ((GeneralLinearGroup.map f).comp ρ)).range) :
    (adZeroRepresentation ρ).invariants = ⊥ := by
  -- The conjugated image contains `U = [[1, 1], [0, 1]]` and its transpose.
  obtain ⟨u, hu⟩ :=
    SpecialLinearGroup.exists_innerAut_map_eq_of_range_mapGL_le hρ ⟨!![1, 1; 0, 1], by simp⟩
  obtain ⟨v, hv⟩ :=
    SpecialLinearGroup.exists_innerAut_map_eq_of_range_mapGL_le hρ ⟨!![1, 0; 1, 1], by simp⟩
  exact invariants_adZeroRepresentation_eq_bot_of_innerAut_map ρ hf Q
    (hu.trans (by ext i j; fin_cases i <;> fin_cases j <;> simp))
    (hv.trans (by ext i j; fin_cases i <;> fin_cases j <;> simp)) h2

/-- **An image containing a conjugate of `SL(2, R)` makes `ad⁰` irreducible.** Let `K` be a field
which is an `R`-algebra, with `2 ≠ 0` in `K`. If `f : k →+* K` is a homomorphism of fields and the
image of `ρ`, after `f` and conjugation by `Q`, contains that of `SL(2, R)`, then `ad⁰ ρ` is
irreducible. For instance, the image of `ρ` may be conjugate to `SL(2, 𝔽_p)` over an extension, for
`p` odd. -/
theorem isIrreducible_adZeroRepresentation_of_range_mapGL_le {R K k G : Type*} [CommRing R]
    [Field K] [Algebra R K] [Field k] [Group G] (h2 : (2 : K) ≠ 0)
    {ρ : G →* GL (Fin 2) k} {f : k →+* K} {Q : GL (Fin 2) K}
    (hρ : (SpecialLinearGroup.mapGL K : SL(2, R) →* GL (Fin 2) K).range ≤
      ((MulAut.conj Q).toMonoidHom.comp ((GeneralLinearGroup.map f).comp ρ)).range) :
    (adZeroRepresentation ρ).IsIrreducible := by
  -- The conjugated image contains `U = [[1, 1], [0, 1]]` and its transpose.
  have hmem (s : SL(2, R)) : ∃ g, (((MulAut.conj Q).toMonoidHom.comp
      ((GeneralLinearGroup.map f).comp ρ)) g : Matrix (Fin 2) (Fin 2) K) =
        (s : Matrix (Fin 2) (Fin 2) R).map (algebraMap R K) :=
    let ⟨g, hg⟩ := hρ ⟨s, rfl⟩
    ⟨g, (congrArg Units.val hg).trans (SpecialLinearGroup.mapGL_coe_matrix s)⟩
  obtain ⟨u, hu⟩ := hmem ⟨!![1, 1; 0, 1], by simp⟩
  obtain ⟨v, hv⟩ := hmem ⟨!![1, 0; 1, 1], by simp⟩
  exact isIrreducible_adZeroRepresentation_of_conj_map f Q (isIrreducible_adZeroRepresentation _
    (hu.trans (by ext i j; fin_cases i <;> fin_cases j <;> simp))
    (hv.trans (by ext i j; fin_cases i <;> fin_cases j <;> simp)) h2)

end RangeMapGLLE

end TauCeti
