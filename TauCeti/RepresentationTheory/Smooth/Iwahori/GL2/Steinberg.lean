/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.TitsSystem
public import TauCeti.RepresentationTheory.Smooth.GeneralizedSteinberg
public import TauCeti.RepresentationTheory.Smooth.Iwahori.GL2.AtkinLehner
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Bruhat
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.FinTwo
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ValuationSubring
import TauCeti.NumberTheory.LocalField.ParabolicQuotient
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Stabilizer
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Elementary
import TauCeti.Topology.LocallyConstant.Compact

/-!
# The Steinberg representation of `GL₂` of a local field and its Iwahori-fixed vectors

Let `F` be a nonarchimedean local field, let `K = GL₂(𝒪[F])`, and let `k` be a field in which `K`
has invertible pro-order, for example of characteristic zero (`TauCeti.hasUnitProOrder_of_algebra`).
The Steinberg representation of `GL₂(F)` over `k` is the space of locally constant functions on the
projective line `GL₂(F) ⧸ B` modulo the constant functions; it is
`TauCeti.TitsSystem.generalizedSteinberg` for the standard Tits system of `GL₂(F)` and the empty set
of simple reflections. Let `I` be the Iwahori subgroup and let `w = (0 1; ϖ 0)` be the Atkin–Lehner
element of a uniformizer `ϖ`.

The group `I` has two orbits on `GL₂(F) ⧸ B`, which `w` exchanges. So the class of the
characteristic function of one of them is an `I`-fixed vector `v` of the Steinberg representation
with `w v = -v`. The group `K` is transitive, so there is no `K`-fixed vector. The representation is
irreducible: a nonconstant function generates, together with the constants, the characteristic
function of an `I`-orbit, and this function generates all locally constant functions. These
properties determine the Steinberg representation among the irreducible representations.

It follows that, for `ρ` irreducible with `ϖ` acting trivially, the dimensions of the
`-1`-eigenspace of `w` on `ρ^I` and of `ρ^K` differ only if `ρ` is the Steinberg representation,
where the difference is `1`, or the trivial one, where it is `-1`. In the trace formula, this is
what allows a test function on `GL₂(F)` to select the Steinberg representation, up to the trivial
representation.

## Main results

* `TauCeti.GL2.generalizedSteinberg_empty_mk_eq_zero_iff`: a function is zero in the Steinberg
  representation if and only if it is constant.
* `TauCeti.GL2.isIrreducible_generalizedSteinberg_empty`: the Steinberg representation is
  irreducible.
* `TauCeti.GL2.invariants_integralGL_generalizedSteinberg_empty`: it has no nonzero `K`-fixed
  vector.
* `exists_mem_invariants_iwahori_generalizedSteinberg_empty_atkinLehnerUnitGL_apply_eq_neg`
  and `finrank_invariants_iwahori_generalizedSteinberg_empty`, in the namespace `TauCeti.GL2`: its
  `I`-fixed vectors are a line, on which `w` acts by `-1`.
* `Representation.IsIrreducible.nonempty_equiv_generalizedSteinberg_empty_iff`: an irreducible
  representation is equivalent to the Steinberg representation if and only if it has no nonzero
  `K`-fixed vector and `w` has the eigenvalue `-1` on its `I`-fixed vectors.
* `finrank_eigenspace_neg_one_inf_invariants_iwahori_add_eq_finrank_spherical_add`, in the namespace
  `Representation.IsIrreducible`: the difference of the two dimensions.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §16, pp. 268–269.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §§9 and 17.
* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995).
-/

public section

open HeckeRing.GLn Matrix TauCeti ValuativeRel Representation Topology

variable {k F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {ϖ : Fˣ}

/-- The Iwahori subgroup of `GL₂(F)`. -/
local notation "𝓘" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) (iwahori (Fin 2) 𝒪[F])

/-- The maximal compact subgroup `GL₂(𝒪[F])` of `GL₂(F)`. -/
local notation "𝓚" => integralGL 𝒪[F] F (Fin 2)

/-- The Steinberg representation of `GL₂(F)`, the locally constant functions on the projective line
modulo the constant functions. -/
local notation "𝓢t" => TitsSystem.generalizedSteinberg (glTitsSystem F 1) k k ∅

namespace TauCeti

namespace GL2

section ProjectiveLine

variable [CommRing k] {B : Subgroup (GL (Fin 2) F)}

/-- Left multiplication by an element of the Iwahori subgroup preserves the condition `|g₁₀| <
|g₀₀|`. -/
private theorem valuation_lt_of_mem_iwahori {c g : GL (Fin 2) F} (hc : c ∈ 𝓘)
    (hg : valuation F (g 1 0) < valuation F (g 0 0)) :
    valuation F ((c * g) 1 0) < valuation F ((c * g) 0 0) := by
  obtain ⟨h00, h01, h10, h11⟩ := (valuation F).mem_map_iwahori_integer_fin_two_iff.1 hc
  have h0 : 0 < valuation F (g 0 0) := zero_le.trans_lt hg
  have h1 : valuation F (c 0 0 * g 0 0) = valuation F (g 0 0) := by rw [map_mul, h00, one_mul]
  have h2 : valuation F (c 0 1 * g 1 0) < valuation F (c 0 0 * g 0 0) := by
    rw [h1, map_mul]
    exact (mul_le_of_le_one_left' h01).trans_lt hg
  rw [Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    (valuation F).map_add_eq_of_lt_left h2, h1]
  refine (valuation F).map_add_lt ?_ ?_
  · rw [map_mul]
    exact mul_lt_of_lt_one_left h0 h10
  · rw [map_mul, h11, one_mul]
    exact hg

/-- The condition `|g₁₀| < |g₀₀|` is invariant under left multiplication by the Iwahori subgroup. -/
private theorem valuation_lt_iff_of_mem_iwahori {c g : GL (Fin 2) F} (hc : c ∈ 𝓘) :
    valuation F ((c * g) 1 0) < valuation F ((c * g) 0 0) ↔
      valuation F (g 1 0) < valuation F (g 0 0) :=
  ⟨fun h ↦ by simpa using valuation_lt_of_mem_iwahori (inv_mem hc) h,
    valuation_lt_of_mem_iwahori hc⟩

variable (B) in
/-- The orbit of the base point of `GL₂(F) ⧸ B` under the Iwahori subgroup, for `B` the upper
triangular subgroup. -/
private def baseOrbit : Set (GL (Fin 2) F ⧸ B) :=
  {x | ∃ g : GL (Fin 2) F, (g : GL (Fin 2) F ⧸ B) = x ∧
    valuation F (g 1 0) < valuation F (g 0 0)}

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Membership of the class of `g` in the orbit of the base point, for any representative `g`. -/
private theorem mk_mem_baseOrbit_iff (hB : ∀ g, g ∈ B ↔ g 1 0 = 0) {g : GL (Fin 2) F} :
    (g : GL (Fin 2) F ⧸ B) ∈ baseOrbit B ↔ valuation F (g 1 0) < valuation F (g 0 0) := by
  refine ⟨fun ⟨h, hg, hlt⟩ ↦ ?_, fun h ↦ ⟨g, rfl, h⟩⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b ∈ B, g = h * b := ⟨h⁻¹ * g, QuotientGroup.eq.1 hg, by group⟩
  have hb0 := (hB b).1 hb
  have hb1 : b 0 0 ≠ 0 := fun h0 ↦
    (GL2Borel.isUnit_apply_one_zero_of_apply_zero_zero_eq_zero h0).ne_zero hb0
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hb0, mul_zero, add_zero, map_mul]
  exact mul_lt_mul_of_pos_right hlt (pos_iff_ne_zero.2 (by simpa using hb1))

/-- The orbit of the base point is open and closed, since the open Iwahori subgroup preserves it
and its complement. -/
private theorem isClopen_baseOrbit (hB : ∀ g, g ∈ B ↔ g 1 0 = 0) : IsClopen (baseOrbit B) := by
  have key (S : Set (GL (Fin 2) F ⧸ B))
      (hS : ∀ c ∈ 𝓘, ∀ g : GL (Fin 2) F, (g : GL (Fin 2) F ⧸ B) ∈ S →
        ((c * g : GL (Fin 2) F) : GL (Fin 2) F ⧸ B) ∈ S) : IsOpen S := by
    refine QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.isOpen_preimage.1 <|
      isOpen_iff_mem_nhds.2 fun g hg ↦ ?_
    refine Filter.mem_of_superset
      (((isOpen_map_iwahori_integer F (Fin 2)).mul_right (t := {g})).mem_nhds
        (Set.mem_mul.2 ⟨1, one_mem _, g, rfl, one_mul g⟩)) ?_
    rintro _ ⟨c, hc, _, rfl, rfl⟩
    exact hS c hc _ hg
  refine ⟨⟨key _ fun c hc g hg ↦ ?_⟩, key _ fun c hc g hg ↦ ?_⟩
  · rwa [Set.mem_compl_iff, mk_mem_baseOrbit_iff hB, valuation_lt_iff_of_mem_iwahori hc,
      ← mk_mem_baseOrbit_iff hB]
  · rwa [mk_mem_baseOrbit_iff hB, valuation_lt_iff_of_mem_iwahori hc, ← mk_mem_baseOrbit_iff hB]

variable (k) in
/-- The characteristic function of the Iwahori orbit of the base point of `GL₂(F) ⧸ B`. -/
private noncomputable def orbitFun (hB : ∀ g, g ∈ B ↔ g 1 0 = 0) :
    LocallyConstant (GL (Fin 2) F ⧸ B) k :=
  LocallyConstant.charFn k (isClopen_baseOrbit hB)

open scoped Classical in
/-- The value of the characteristic function of the orbit of the base point at the class of `g`. -/
private theorem orbitFun_mk (hB : ∀ g, g ∈ B ↔ g 1 0 = 0) (g : GL (Fin 2) F) :
    orbitFun k hB (g : GL (Fin 2) F ⧸ B) =
      if valuation F (g 1 0) < valuation F (g 0 0) then 1 else 0 := by
  rw [orbitFun, LocallyConstant.coe_charFn, Set.indicator_apply, Pi.one_apply]
  simp only [mk_mem_baseOrbit_iff hB]

/-- The characteristic function of the Iwahori orbit of the base point is fixed by the Iwahori
subgroup. -/
private theorem rep_orbitFun_of_mem_iwahori (hB : ∀ g, g ∈ B ↔ g 1 0 = 0) {c : GL (Fin 2) F}
    (hc : c ∈ 𝓘) :
    locallyConstantRep k (GL (Fin 2) F) (GL (Fin 2) F ⧸ B) k c (orbitFun k hB) = orbitFun k hB := by
  refine LocallyConstant.ext fun x ↦ ?_
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [locallyConstantRep_apply_mk, orbitFun_mk, orbitFun_mk]
    exact if_congr (valuation_lt_iff_of_mem_iwahori (inv_mem hc)) rfl rfl

/-- The Atkin–Lehner element exchanges the two Iwahori orbits on `GL₂(F) ⧸ B`. -/
private theorem rep_atkinLehnerUnitGL_orbitFun (hϖ : IsUniformizer F ϖ)
    (hB : ∀ g, g ∈ B ↔ g 1 0 = 0) :
    locallyConstantRep k (GL (Fin 2) F) (GL (Fin 2) F ⧸ B) k (atkinLehnerUnitGL ϖ)
        (orbitFun k hB) = LocallyConstant.const _ 1 - orbitFun k hB := by
  refine LocallyConstant.ext fun x ↦ ?_
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [locallyConstantRep_apply_mk, orbitFun_mk, sub_apply, orbitFun_mk,
      LocallyConstant.coe_const, Function.const_apply]
    have hϖ0 : 0 < valuation F (ϖ : F) := pos_iff_ne_zero.2 (by simp)
    have h10 : ((atkinLehnerUnitGL ϖ)⁻¹ * g) 1 0 = g 0 0 := by
      simp [Units.val_mul, Matrix.mul_apply, -coe_units_inv]
    have h00 : ((atkinLehnerUnitGL ϖ)⁻¹ * g) 0 0 = (ϖ : F)⁻¹ * g 1 0 := by
      simp [Units.val_mul, Matrix.mul_apply, -coe_units_inv]
    have hle : valuation F (g 1 0) < valuation F (g 0 0) ↔
        valuation F (g 1 0) ≤ valuation F (ϖ : F) * valuation F (g 0 0) := by
      rcases eq_or_ne (g 0 0) 0 with h0 | h0
      · have h1 : g 1 0 ≠ 0 :=
          (GL2Borel.isUnit_apply_one_zero_of_apply_zero_zero_eq_zero h0).ne_zero
        simp [h0, h1]
      · have h1 : 0 < valuation F (g 0 0) := pos_iff_ne_zero.2 (by simpa using h0)
        rw [← div_lt_one₀ h1, ← div_le_iff₀ h1, ← map_div₀, hϖ.valuation_eq, le_uniformizer_iff]
    have h : valuation F (((atkinLehnerUnitGL ϖ)⁻¹ * g) 1 0) <
        valuation F (((atkinLehnerUnitGL ϖ)⁻¹ * g) 0 0) ↔
        ¬ valuation F (g 1 0) < valuation F (g 0 0) := by
      rw [h10, h00, map_mul, map_inv₀, lt_inv_mul_iff₀ hϖ0, hle, not_le]
    rw [if_congr h rfl rfl]
    by_cases h' : valuation F (g 1 0) < valuation F (g 0 0) <;> simp [h']

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A matrix with nonzero upper left entry has the class of a lower unitriangular matrix. -/
private theorem mk_eq_mk_transvectionUnit (hB : ∀ g, g ∈ B ↔ g 1 0 = 0) {g : GL (Fin 2) F}
    (hg : g 0 0 ≠ 0) : (g : GL (Fin 2) F ⧸ B) =
      (transvectionUnit Fin.zero_ne_one.symm (g 1 0 / g 0 0) : GL (Fin 2) F) := by
  refine (QuotientGroup.eq.2 ((hB _).2 ?_)).symm
  rw [transvectionUnit_inv]
  simp [Matrix.mul_apply, transvection, hg]

/-- A function on `GL₂(F) ⧸ B` invariant under the Iwahori subgroup is a combination of a constant
and of the characteristic function of the orbit of the base point. -/
private theorem eq_const_add_smul_orbitFun (hB : ∀ g, g ∈ B ↔ g 1 0 = 0)
    {f : LocallyConstant (GL (Fin 2) F ⧸ B) k}
    (hf : ∀ c ∈ 𝓘, locallyConstantRep k (GL (Fin 2) F) (GL (Fin 2) F ⧸ B) k c f = f) :
    ∃ a b : k, f = LocallyConstant.const _ a + b • orbitFun k hB := by
  have hf' (c : GL (Fin 2) F) (hc : c ∈ 𝓘) (g : GL (Fin 2) F) :
      f ((c * g : GL (Fin 2) F) : GL (Fin 2) F ⧸ B) = f (g : GL (Fin 2) F ⧸ B) := by
    simpa using LocallyConstant.congr_fun (hf c⁻¹ (inv_mem hc)) (g : GL (Fin 2) F ⧸ B)
  set s : GL (Fin 2) F := permutationGL (Equiv.swap 0 1)
  refine ⟨f (s : GL (Fin 2) F ⧸ B),
    f ((1 : GL (Fin 2) F) : GL (Fin 2) F ⧸ B) - f (s : GL (Fin 2) F ⧸ B), ?_⟩
  refine LocallyConstant.ext fun x ↦ ?_
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [add_apply, smul_apply, orbitFun_mk,
      LocallyConstant.coe_const, Function.const_apply]
    split_ifs with h
    · have h0 : g 0 0 ≠ 0 := fun h0 ↦ by simp [h0] at h
      have h1 : transvectionUnit Fin.zero_ne_one.symm (g 1 0 / g 0 0) ∈ 𝓘 := by
        rw [(valuation F).mem_map_iwahori_integer_fin_two_iff]
        simpa [transvection, div_lt_one₀ (pos_of_gt h)] using h
      rw [mk_eq_mk_transvectionUnit hB h0, ← mul_one (transvectionUnit _ _), hf' _ h1]
      simp
    · have h0 : g 1 0 ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero, not_lt, nonpos_iff_eq_zero, map_eq_zero] at h
        exact (GL2Borel.isUnit_apply_one_zero_of_apply_zero_zero_eq_zero h).ne_zero h0
      have h1 : transvectionUnit Fin.zero_ne_one (g 0 0 / g 1 0) ∈ 𝓘 := by
        have h2 : 0 < valuation F (g 1 0) := pos_iff_ne_zero.2 (by simpa using h0)
        rw [(valuation F).mem_map_iwahori_integer_fin_two_iff]
        simpa [transvection, div_le_one₀ h2] using h
      have h2 : (g : GL (Fin 2) F ⧸ B) =
          (transvectionUnit Fin.zero_ne_one (g 0 0 / g 1 0) * s : GL (Fin 2) F) := by
        refine (QuotientGroup.eq.2 ((hB _).2 ?_)).symm
        rw [_root_.mul_inv_rev, transvectionUnit_inv, permutationGL_swap_inv, mul_assoc]
        simp [Matrix.mul_apply, transvection, h0]
      rw [h2, hf' _ h1]
      simp

omit [CommRing k] in
/-- **Uniform local constancy near the base point.** For a locally constant function `f` on
`GL₂(F) ⧸ B`, with base point `o`, and a compact set `Q` of matrices, there is an `n` such that
`f (g (1 0; y 1) o) = f (g o)` for all `g ∈ Q` and all `y` with `|y| ≤ |ϖ|ⁿ`. -/
private theorem exists_forall_apply_mul_transvectionUnit (hϖ : IsUniformizer F ϖ)
    (f : LocallyConstant (GL (Fin 2) F ⧸ B) k) {Q : Set (GL (Fin 2) F)} (hQ : IsCompact Q) :
    ∃ n : ℕ, ∀ y : F, valuation F y ≤ valuation F (ϖ : F) ^ n → ∀ g ∈ Q,
      f ((g * transvectionUnit Fin.zero_ne_one.symm y : GL (Fin 2) F) : GL (Fin 2) F ⧸ B) =
        f (g : GL (Fin 2) F ⧸ B) := by
  obtain ⟨U, hUo, hU0, hU⟩ := (f.isLocallyConstant.comp_continuous
    (f := fun p : GL (Fin 2) F × F ↦ ((p.1 * transvectionUnit Fin.zero_ne_one.symm p.2 :
      GL (Fin 2) F) : GL (Fin 2) F ⧸ B)) (QuotientGroup.continuous_mk.comp
        (continuous_fst.mul ((continuous_transvectionUnit _).comp
          continuous_snd)))).exists_isOpen_forall_mem_eq hQ (0 : F)
  obtain ⟨m, -, hm⟩ := (hasBasis_nhds_zero_valuation_le_uniformizer_zpow F).mem_iff.1
    (hUo.mem_nhds hU0)
  refine ⟨m.toNat, fun y hy g hg ↦ ?_⟩
  have hyU : y ∈ U := hm <| hy.trans <| by
    rw [hϖ.valuation_eq, ← zpow_natCast]
    exact zpow_le_zpow_right_of_le_one₀ uniformizer_pos uniformizer_lt_one.le (Int.self_le_toNat m)
  simpa using hU y hyU g hg

omit [CommRing k] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- If `f (g (1 0; z 1) o) = f (g o)` for all `g ∈ Q` and all `z` with `|z| ≤ γ`, then
`f (b y o) = f (b o)` for all `b ∈ Q` and all `y` with `|y₁₀| < γ |y₀₀|`, since `y o` is the point
`(1 0; z 1) o` for `z = y₁₀ / y₀₀`. -/
private theorem apply_mk_mul_eq_of_valuation_lt (hB : ∀ g, g ∈ B ↔ g 1 0 = 0)
    {f : GL (Fin 2) F ⧸ B → k} {Q : Set (GL (Fin 2) F)} {γ : ValueGroupWithZero F}
    (hf : ∀ y : F, valuation F y ≤ γ → ∀ g ∈ Q,
      f ((g * transvectionUnit Fin.zero_ne_one.symm y : GL (Fin 2) F) : GL (Fin 2) F ⧸ B) =
        f (g : GL (Fin 2) F ⧸ B)) {b y : GL (Fin 2) F} (hb : b ∈ Q)
    (hy : valuation F (y 1 0) < γ * valuation F (y 0 0)) :
    f ((b * y : GL (Fin 2) F) : GL (Fin 2) F ⧸ B) = f (b : GL (Fin 2) F ⧸ B) := by
  have hy0 : 0 < valuation F (y 0 0) := pos_iff_ne_zero.2 fun h ↦ by simp [h] at hy
  have h := congrArg (b • ·) (mk_eq_mk_transvectionUnit hB (g := y) (by simpa using hy0.ne'))
  simp only [MulAction.Quotient.smul_mk, smul_eq_mul] at h
  rw [h]
  exact hf _ (by rw [map_div₀, div_le_iff₀ hy0]; exact hy.le) b hb

/-- The translate `h = diag(ϖⁿ, 1)⁻¹ • 1_{Io}` of the characteristic function of the orbit of the
base point `o`: it is the characteristic function of the classes of the `g` with `|g₁₀| < |ϖ|ⁿ
|g₀₀|`, and it is fixed by every `y ∈ GL₂(𝒪[F])` with `y o` in this set. -/
private theorem exists_rep_orbitFun_apply_mk (hϖ : IsUniformizer F ϖ)
    (hB : ∀ g, g ∈ B ↔ g 1 0 = 0) (n : ℕ) :
    ∃ (t : GL (Fin 2) F) (h : LocallyConstant (GL (Fin 2) F ⧸ B) k),
      h = locallyConstantRep k (GL (Fin 2) F) (GL (Fin 2) F ⧸ B) k t (orbitFun k hB) ∧
      (∀ g : GL (Fin 2) F, h (g : GL (Fin 2) F ⧸ B) =
        if valuation F (g 1 0) < valuation F (ϖ : F) ^ n * valuation F (g 0 0) then 1 else 0) ∧
      ∀ y ∈ 𝓚, valuation F (y 1 0) < valuation F (ϖ : F) ^ n * valuation F (y 0 0) →
        locallyConstantRep k (GL (Fin 2) F) (GL (Fin 2) F ⧸ B) k y h = h := by
  let t : GL (Fin 2) F := GeneralLinearGroup.diagonal ![ϖ ^ n, 1]
  refine ⟨t⁻¹, _, rfl, fun g ↦ ?_, fun y hyK hy ↦ ?_⟩
  · have h1 : (t * g) 1 0 = g 1 0 := by simp [t, Matrix.mul_apply]
    have h2 : (t * g) 0 0 = (ϖ : F) ^ n * g 0 0 := by simp [t, Matrix.mul_apply]
    rw [locallyConstantRep_apply_mk, inv_inv, orbitFun_mk, h1, h2, map_mul, map_pow]
  · have hϖ0 : 0 < valuation F (ϖ : F) := pos_iff_ne_zero.2 (by simp)
    have hpow : valuation F (ϖ : F) ^ n ≤ 1 :=
      pow_le_one₀ zero_le (hϖ.valuation_eq.trans_le uniformizer_lt_one.le)
    obtain ⟨hle, hdet⟩ :=
      (Valuation.integer.integers (valuation F)).mem_range_map_algebraMap_iff.1 hyK
    have h10 : valuation F (y 1 0) < 1 :=
      hy.trans_le ((mul_le_of_le_one_left' hpow).trans (hle 0 0))
    obtain ⟨h00, h01, -, h11⟩ := (valuation F).mem_map_iwahori_integer_fin_two_iff.1 <|
      (valuation F).mem_map_iwahori_integer_iff.2 ⟨hle, by simp [Fin.forall_fin_two, h10], hdet⟩
    have hI : t * y * t⁻¹ ∈ 𝓘 := by
      rw [(valuation F).diagonal_vec2_one_mul_mul_inv_mem_map_iwahori_integer_iff]
      refine ⟨h00, ?_, ?_, h11⟩
      · rw [Units.val_pow_eq_pow_val, map_mul, map_pow]
        exact (mul_le_of_le_one_left' hpow).trans h01
      · rw [Units.val_pow_eq_pow_val, map_div₀, map_pow, div_lt_one₀ (pow_pos hϖ0 n)]
        simpa [h00] using hy
    have hyt : y * t⁻¹ = t⁻¹ * (t * y * t⁻¹) := by group
    rw [← mul_apply_eq_comp, ← map_mul, hyt, map_mul, mul_apply_eq_comp,
      rep_orbitFun_of_mem_iwahori hB hI]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The group `GL₂(𝒪[F])` is transitive on `GL₂(F) ⧸ B`. This is
`TauCeti.exists_mem_integralGL_mk_eq` for the ranking `id`. -/
private theorem exists_mem_integralGL_fin_two_mk_eq (hB : ∀ g, g ∈ B ↔ g 1 0 = 0)
    (x : GL (Fin 2) F ⧸ B) : ∃ a ∈ 𝓚, (a : GL (Fin 2) F ⧸ B) = x := by
  obtain rfl : B = blockTriangularGroup F id := by
    rw [blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id]
    exact Subgroup.ext fun g ↦ (hB g).trans GL2Borel.mem_iff.symm
  exact exists_mem_integralGL_mk_eq id x

/-- Let `h` be the characteristic function of the classes of the `g` with `|g₁₀| < γ |g₀₀|`. If it
is fixed by the `y ∈ GL₂(𝒪[F])` satisfying this condition, then these `y` are its stabilizer in
`GL₂(𝒪[F])`. -/
private theorem mem_stabilizer_iff_valuation_lt [Nontrivial k]
    {h : LocallyConstant (GL (Fin 2) F ⧸ B) k}
    {γ : ValueGroupWithZero F} (hγ : γ ≠ 0)
    (hh : ∀ g : GL (Fin 2) F, h (g : GL (Fin 2) F ⧸ B) =
      if valuation F (g 1 0) < γ * valuation F (g 0 0) then 1 else 0)
    (hstab : ∀ y ∈ 𝓚, valuation F (y 1 0) < γ * valuation F (y 0 0) →
      locallyConstantRep k (GL (Fin 2) F) (GL (Fin 2) F ⧸ B) k y h = h) (y : 𝓚) :
    y ∈ Representation.stabilizer
        ((locallyConstantRep k (GL (Fin 2) F) (GL (Fin 2) F ⧸ B) k).comp (𝓚).subtype) h ↔
      valuation F (y.val 1 0) < γ * valuation F (y.val 0 0) := by
  refine Representation.mem_stabilizer.trans ⟨fun hy ↦ by_contra fun h2 ↦ ?_, hstab y y.property⟩
  have h1 := (locallyConstantRep_apply_mk (R := k) y.val h _).symm.trans
    (LocallyConstant.congr_fun hy (y.val : GL (Fin 2) F ⧸ B))
  rw [inv_mul_cancel, hh, hh, ite_eq_right h2,
    ite_eq_left (by simp [pos_iff_ne_zero, hγ])] at h1
  exact one_ne_zero h1

/-- **The characteristic function of the Iwahori orbit of the base point `o` generates the locally
constant functions on `GL₂(F) ⧸ B`.** A translate `h` of it is the characteristic function of a
small neighbourhood `D o` of `o`, for a compact open subgroup `D` of `K = GL₂(𝒪[F])`. The translates
of `D o` by `K ⧸ D` partition `GL₂(F) ⧸ B`, and a given function is constant on each of them if `D
o` is small enough. -/
private theorem eq_top_of_orbitFun_mem [Nontrivial k] [CompactSpace (GL (Fin 2) F ⧸ B)]
    (hϖ : IsUniformizer F ϖ) (hB : ∀ g, g ∈ B ↔ g 1 0 = 0)
    {N : Submodule k (LocallyConstant (GL (Fin 2) F ⧸ B) k)}
    (hN : ∀ g, ∀ f ∈ N, locallyConstantRep k (GL (Fin 2) F) (GL (Fin 2) F ⧸ B) k g f ∈ N)
    (h0 : orbitFun k hB ∈ N) : N = ⊤ := by
  classical
  refine eq_top_iff.2 fun f _ ↦ ?_
  obtain ⟨n, hn⟩ := exists_forall_apply_mul_transvectionUnit hϖ f
    (isCompact_iff_compactSpace.2 (compactSpace_integralGL_integer F (Fin 2)))
  obtain ⟨t, h, hth, hh, hstab⟩ := exists_rep_orbitFun_apply_mk (k := k) hϖ hB n
  -- `D` is the stabilizer of `h` in `K`; it consists of the `y ∈ K` with `h (y o) = 1`.
  let σ : Representation k 𝓚 (LocallyConstant (GL (Fin 2) F ⧸ B) k) :=
    (locallyConstantRep k (GL (Fin 2) F) (GL (Fin 2) F ⧸ B) k).comp (𝓚).subtype
  let D : Subgroup 𝓚 := σ.stabilizer h
  have := D.quotient_finite_of_isOpen (IsSmooth.isOpen_stabilizer (ρ := σ) h)
  have := Fintype.ofFinite (𝓚 ⧸ D)
  have hσ (y : 𝓚) (g : GL (Fin 2) F) : σ y h (g : GL (Fin 2) F ⧸ B) =
      h (((y : GL (Fin 2) F)⁻¹ * g : GL (Fin 2) F) : GL (Fin 2) F ⧸ B) :=
    locallyConstantRep_apply_mk y.val h g
  have hD (y : 𝓚) : y ∈ D ↔
      valuation F (y.val 1 0) < valuation F (ϖ : F) ^ n * valuation F (y.val 0 0) :=
    mem_stabilizer_iff_valuation_lt (by simp) hh hstab y
  -- `f` is the sum over `a ∈ K ⧸ D` of `f (a o)` times the characteristic function of `a D o`.
  suffices hf : f = ∑ q : 𝓚 ⧸ D, f ((q.out.val : GL (Fin 2) F) : GL (Fin 2) F ⧸ B) • σ q.out h by
    rw [hf]
    exact N.sum_mem fun q _ ↦ N.smul_mem _ (hN _ _ (hth ▸ hN _ _ h0))
  refine LocallyConstant.ext fun x ↦ ?_
  obtain ⟨a, ha, rfl⟩ := exists_mem_integralGL_fin_two_mk_eq hB x
  have hsum (q : 𝓚 ⧸ D) : σ q.out h (a : GL (Fin 2) F ⧸ B) =
      if q = ((⟨a, ha⟩ : 𝓚) : 𝓚 ⧸ D) then 1 else 0 := by
    rw [hσ, hh]
    have h1 := hD (q.out⁻¹ * ⟨a, ha⟩)
    rw [Subgroup.coe_mul, Subgroup.coe_inv, ← QuotientGroup.eq, QuotientGroup.out_eq'] at h1
    exact if_congr h1.symm rfl rfl
  have hev := map_sum (FunLike.evalLinearMap k (LocallyConstant (GL (Fin 2) F ⧸ B) k)
    (a : GL (Fin 2) F ⧸ B)) (fun q : 𝓚 ⧸ D ↦
      f ((q.out.val : GL (Fin 2) F) : GL (Fin 2) F ⧸ B) • σ q.out h) Finset.univ
  simp only [FunLike.evalLinearMap_apply, smul_apply, hsum, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hev
  rw [hev]
  -- The representative `b` of `a D` satisfies `a = b y` with `y ∈ D`, so `f (a o) = f (b o)`.
  obtain ⟨b, hb⟩ : ∃ b, b = (((⟨a, ha⟩ : 𝓚) : 𝓚 ⧸ D)).out := ⟨_, rfl⟩
  have h1 := (hD (b⁻¹ * ⟨a, ha⟩)).1 (QuotientGroup.eq.1 (hb ▸ Quotient.out_eq' _))
  rw [Subgroup.coe_mul, Subgroup.coe_inv] at h1
  rw [← hb, ← apply_mk_mul_eq_of_valuation_lt hB hn b.property h1, mul_inv_cancel_left]

/-- **Contraction to the base point.** Every value `f (g o)` is the value at the base point `o` of
the function `U_a f`, for some `a`: the powers of `diag(ϖ, 1)⁻¹` contract the Iwahori orbit `I o` to
`o`, so `f` is constant on `g diag(ϖ, 1)⁻ⁿ I o` for large `n`. -/
private theorem exists_uOperator_apply_one_eq (hϖ : IsUniformizer F ϖ)
    (hB : ∀ g, g ∈ B ↔ g 1 0 = 0) (hI : HasUnitProOrder k 𝓘)
    [IsSmooth (locallyConstantRep k (GL (Fin 2) F) (GL (Fin 2) F ⧸ B) k)]
    (f : LocallyConstant (GL (Fin 2) F ⧸ B) k) (g : GL (Fin 2) F) :
    ∃ a, (locallyConstantRep k (GL (Fin 2) F) (GL (Fin 2) F ⧸ B) k).uOperator 𝓘 hI a f
      ((1 : GL (Fin 2) F) : GL (Fin 2) F ⧸ B) = f (g : GL (Fin 2) F ⧸ B) := by
  let σ := locallyConstantRep k (GL (Fin 2) F) (GL (Fin 2) F ⧸ B) k
  obtain ⟨n, hn⟩ := exists_forall_apply_mul_transvectionUnit hϖ f (isCompact_singleton (x := g))
  let t : GL (Fin 2) F := GeneralLinearGroup.diagonal ![ϖ ^ n, 1]
  have ht : t⁻¹ = GeneralLinearGroup.diagonal ![ϖ ^ n, 1]⁻¹ := (map_inv _ _).symm
  let ev := FunLike.evalLinearMap k (LocallyConstant (GL (Fin 2) F ⧸ B) k)
    ((1 : GL (Fin 2) F) : GL (Fin 2) F ⧸ B)
  have hev (d : GL (Fin 2) F) (hd : d ∈ 𝓘) :
      ev (σ d (σ (t * g⁻¹) f)) = f (g : GL (Fin 2) F ⧸ B) := by
    obtain ⟨h00, -, h10, -⟩ := (valuation F).mem_map_iwahori_integer_fin_two_iff.1 (inv_mem hd)
    have h1 : (t⁻¹ * d⁻¹) 1 0 = d⁻¹ 1 0 := by
      simp [ht, Matrix.mul_apply, -map_inv, -coe_units_inv]
    have h2 : (t⁻¹ * d⁻¹) 0 0 = ((ϖ : F) ^ n)⁻¹ * d⁻¹ 0 0 := by
      simp [ht, Matrix.mul_apply, -map_inv, -coe_units_inv]
    have h3 := apply_mk_mul_eq_of_valuation_lt hB hn (Set.mem_singleton g) (y := t⁻¹ * d⁻¹) <| by
      rw [h1, h2, map_mul, h00, mul_one, map_inv₀, map_pow, mul_inv_cancel₀ (by simp)]
      exact h10
    have h4 : g * (t⁻¹ * d⁻¹) = (t * g⁻¹)⁻¹ * (d⁻¹ * 1) := by group
    rw [← h3, h4, FunLike.evalLinearMap_apply, locallyConstantRep_apply_mk,
      locallyConstantRep_apply_mk]
  have h2 := hev 1 (one_mem _)
  rw [map_one, one_apply_eq_self] at h2
  have h1 := map_smoothAverage_of_forall_apply_eq (σ.comp (𝓘).subtype) hI ev
    (v := σ (t * g⁻¹) f) fun d ↦ (hev d d.property).trans h2.symm
  rw [← uOperator_apply, h2] at h1
  exact ⟨t * g⁻¹, h1⟩

/-- If every `U_g f` is a constant function, its value does not depend on `g`: it is invariant under
left translation of `g` by `GL₂(𝒪[F])` and by the Atkin–Lehner element, which generate `GL₂(F)`. -/
private theorem eq_of_forall_uOperator_eq_const (hϖ : IsUniformizer F ϖ)
    (hI : HasUnitProOrder k 𝓘) (hK : HasUnitProOrder k 𝓚)
    [IsSmooth (locallyConstantRep k (GL (Fin 2) F) (GL (Fin 2) F ⧸ B) k)]
    {f : LocallyConstant (GL (Fin 2) F ⧸ B) k} {c : GL (Fin 2) F → k}
    (hc : ∀ g, (locallyConstantRep k (GL (Fin 2) F) (GL (Fin 2) F ⧸ B) k).uOperator 𝓘 hI g f =
      LocallyConstant.const _ (c g)) (g : GL (Fin 2) F) : c g = c 1 := by
  let σ := locallyConstantRep k (GL (Fin 2) F) (GL (Fin 2) F ⧸ B) k
  obtain ⟨π, hπ, hπϖ⟩ := (isUniformizer_iff_exists_irreducible F ϖ).1 hϖ
  let H : Subgroup (GL (Fin 2) F) :=
    { carrier := {h | ∀ g, c (h * g) = c g}
      mul_mem' := fun {a b} ha hb g ↦ by rw [mul_assoc, ha, hb]
      one_mem' := fun g ↦ by rw [one_mul]
      inv_mem' := fun {a} ha g ↦ by rw [← ha, mul_inv_cancel_left] }
  have hinj {a b : k} (hab : LocallyConstant.const (GL (Fin 2) F ⧸ B) a =
      LocallyConstant.const _ b) : a = b :=
    LocallyConstant.congr_fun hab ((1 : GL (Fin 2) F) : GL (Fin 2) F ⧸ B)
  -- Averaging the constant function `U_g f` over `K` shows that it is the average of `ρ(g) f`.
  have hav (g : GL (Fin 2) F) : LocallyConstant.const _ (c g) = σ.uOperator 𝓚 hK g f := by
    have h1 := map_smoothAverage_of_forall_apply_eq (σ.comp (𝓘).subtype) hI
      (smoothAverage (σ.comp (𝓚).subtype) hK) (v := σ g f) fun d ↦
        smoothAverage_apply_apply (σ.comp (𝓚).subtype) hK
          ⟨d, Subgroup.map_le_range _ _ d.property⟩ _
    rw [← uOperator_apply, hc, ← uOperator_apply] at h1
    rw [← h1]
    exact (smoothAverage_apply_of_mem_invariants _ hK fun x ↦
      locallyConstantRep_apply_const x.val _).symm
  have hKH : 𝓚 ≤ H := fun x hx g ↦ hinj <| by
    rw [hav, hav]
    exact LinearMap.congr_fun (σ.uOperator_mul_left_of_mem 𝓚 hK hx g) f
  have hwH : atkinLehnerUnitGL ϖ ∈ H := fun g ↦ hinj <| by
    rw [← hc, σ.uOperator_mul_left_apply_of_mem_normalizer 𝓘 hI
      (atkinLehnerUnitGL_mem_normalizer_map_iwahori hπ.maximalIdeal_eq hπϖ.symm), hc]
    exact locallyConstantRep_apply_const _ _
  have := eq_top_of_range_map_algebraMap_le_of_atkinLehnerUnitGL_mem hπ hπϖ.symm hKH hwH
  simpa using (this ▸ Subgroup.mem_top g : g ∈ H) 1

/-- **A nonconstant function generates the characteristic function of the Iwahori orbit of the base
point, modulo constants.** Otherwise the averages over the Iwahori subgroup of all translates of `f`
are constant functions, with the same value, and the values of `f` are among theirs. -/
private theorem orbitFun_mem_of_mem {k : Type*} [Field k] [CompactSpace (GL (Fin 2) F ⧸ B)]
    (hϖ : IsUniformizer F ϖ) (hK : HasUnitProOrder k 𝓚) (hB : ∀ g, g ∈ B ↔ g 1 0 = 0)
    {N : Submodule k (LocallyConstant (GL (Fin 2) F ⧸ B) k)}
    (hN : ∀ g, ∀ f ∈ N, locallyConstantRep k (GL (Fin 2) F) (GL (Fin 2) F ⧸ B) k g f ∈ N)
    (hc : ∀ c, LocallyConstant.const _ c ∈ N) {f : LocallyConstant (GL (Fin 2) F ⧸ B) k}
    (hfN : f ∈ N) (hf : ∀ c, f ≠ LocallyConstant.const _ c) : orbitFun k hB ∈ N := by
  have hI : HasUnitProOrder k 𝓘 := hK.map_iwahori_integer
  let σ := locallyConstantRep k (GL (Fin 2) F) (GL (Fin 2) F ⧸ B) k
  let S : Subrepresentation σ := ⟨N, fun g f hf ↦ hN g f hf⟩
  by_contra h0
  have hconst (g : GL (Fin 2) F) : ∃ c, σ.uOperator 𝓘 hI g f = LocallyConstant.const _ c := by
    have hS : σ.uOperator 𝓘 hI g f ∈ N := uOperator_apply_mem_subrepresentation σ 𝓘 hI S g hfN
    obtain ⟨a, b, hab⟩ := eq_const_add_smul_orbitFun hB (f := σ.uOperator 𝓘 hI g f)
      fun c hc ↦ uOperator_apply_mem_invariants σ 𝓘 hI g f ⟨c, hc⟩
    refine ⟨a, ?_⟩
    have hb : b = 0 := by_contra fun hb ↦ h0 <| (N.smul_mem_iff hb).1 <| by
      rw [hab] at hS
      exact (N.add_mem_iff_right (hc a)).1 hS
    rw [hab, hb, zero_smul, add_zero]
  choose c hc using hconst
  refine hf (c 1) (LocallyConstant.ext fun x ↦ ?_)
  induction x using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨a, ha⟩ := exists_uOperator_apply_one_eq hϖ hB hI f g
    rw [← ha, hc, eq_of_forall_uOperator_eq_const hϖ hI hK hc a, LocallyConstant.coe_const,
      Function.const_apply, Function.const_apply]

end ProjectiveLine

section Steinberg

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The parabolic subgroup of `GL₂(F)` of the empty set of simple reflections is the upper
triangular subgroup. -/
private theorem mem_standardParabolic_empty_iff (g : GL (Fin 2) F) :
    g ∈ (glTitsSystem F 1).standardParabolic ∅ ↔ g 1 0 = 0 := by
  rw [TitsSystem.standardParabolic_empty, glTitsSystem_subgroupB]
  exact GL2Borel.mem_iff

/-- The projective line `GL₂(F) ⧸ B` is compact, so that the Steinberg representation is smooth. -/
private instance : CompactSpace (GL (Fin (1 + 1)) F ⧸ (glTitsSystem F 1).subgroupB) := by
  rw [glTitsSystem_subgroupB, ← blockTriangularGroup_eq_upperTriangularGroup_of_strictMono
    strictMono_id]
  infer_instance

/-- A function on the projective line vanishes in the Steinberg representation if and only if it is
constant. -/
theorem generalizedSteinberg_empty_mk_eq_zero_iff
    {R M F : Type*} [Ring R] [AddCommGroup M] [Module R M] [Field F] [TopologicalSpace F]
    [IsTopologicalRing F]
    {f : LocallyConstant (GL (Fin 2) F ⧸ (glTitsSystem F 1).standardParabolic ∅) M} :
    (Submodule.Quotient.mk f : _ ⧸ (glTitsSystem F 1).steinbergRelations R M ∅) = 0 ↔
      ∃ c, f = LocallyConstant.const _ c := by
  have hempty : ({glTitsSystemSimple F 1 0}ᶜ : Set (glTitsSystem F 1).simple) = ∅ := by
    refine Set.compl_empty_iff.2 (Set.eq_univ_of_forall fun ⟨s, hs⟩ ↦ ?_)
    obtain ⟨i, rfl⟩ := (glTitsSystem_simple F 1).le hs
    obtain rfl := Subsingleton.elim i 0
    exact Subtype.ext (coe_glTitsSystemSimple F 1 0).symm
  have h : (glTitsSystem F 1).steinbergRelations R M ∅ =
      LinearMap.range (LocallyConstant.constₗ R) :=
    hempty ▸ TitsSystem.steinbergRelations_compl_singleton (R := R) (M := M)
      (glTitsSystemSimple F 1 0)
  rw [Submodule.Quotient.mk_eq_zero, h]
  exact exists_congr fun _ ↦ eq_comm

variable (k) in
/-- **The Iwahori-fixed vectors of the Steinberg representation of `GL₂`**: they contain a nonzero
vector on which the Atkin–Lehner element of a uniformizer acts by `-1`. -/
theorem exists_mem_invariants_iwahori_generalizedSteinberg_empty_atkinLehnerUnitGL_apply_eq_neg
    [CommRing k] [Nontrivial k] (hϖ : IsUniformizer F ϖ) :
    ∃ v ≠ 0, v ∈ invariants ((𝓢t).comp (𝓘).subtype) ∧ 𝓢t (atkinLehnerUnitGL ϖ) v = -v := by
  have hB := mem_standardParabolic_empty_iff (F := F)
  refine ⟨Submodule.Quotient.mk (orbitFun k hB), fun h0 ↦ ?_, fun c ↦ ?_, ?_⟩
  · obtain ⟨c, hc⟩ := generalizedSteinberg_empty_mk_eq_zero_iff.1 h0
    have h1 := LocallyConstant.congr_fun hc ((1 : GL (Fin 2) F) : GL (Fin 2) F ⧸ _)
    have h2 := LocallyConstant.congr_fun hc
      ((permutationGL (Equiv.swap 0 1) : GL (Fin 2) F) : GL (Fin 2) F ⧸ _)
    rw [orbitFun_mk] at h1 h2
    exact one_ne_zero ((by simpa using h1 : (1 : k) = c).trans (by simpa using h2.symm : c = 0))
  · exact (TitsSystem.generalizedSteinberg_apply_mk ∅ c.val _).trans
      (congrArg _ (rep_orbitFun_of_mem_iwahori hB c.property))
  · rw [TitsSystem.generalizedSteinberg_apply_mk, rep_atkinLehnerUnitGL_orbitFun hϖ hB,
      Submodule.Quotient.mk_sub, generalizedSteinberg_empty_mk_eq_zero_iff.2 ⟨1, rfl⟩, zero_sub]

variable [Field k]

/-- **The Steinberg representation of `GL₂` of a nonarchimedean local field is irreducible**, over a
field in which `GL₂(𝒪[F])` has invertible pro-order. -/
theorem isIrreducible_generalizedSteinberg_empty (hK : HasUnitProOrder k 𝓚) :
    (𝓢t).IsIrreducible := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer F
  have := Subgroup.compactSpace_quotient_of_le
    ((glTitsSystem F 1).subgroupB_le_standardParabolic ∅)
  have hB := mem_standardParabolic_empty_iff (F := F)
  have key (S : Subrepresentation 𝓢t) (hS : S ≠ ⊥) : S = ⊤ := by
    let N := S.toSubmodule.comap ((glTitsSystem F 1).steinbergRelations k k ∅).mkQ
    have hmem (f) : f ∈ N ↔ Submodule.Quotient.mk f ∈ S.toSubmodule := by
      rw [Submodule.mem_comap, Submodule.mkQ_apply]
    have hN : ∀ g, ∀ f ∈ N, locallyConstantRep k _ _ k g f ∈ N := fun g f hf ↦ by
      rw [hmem, ← TitsSystem.generalizedSteinberg_apply_mk]
      exact S.apply_mem_toSubmodule g ((hmem f).1 hf)
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1
      (mt (fun h ↦ Subrepresentation.toSubmodule_injective h) hS)
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hconst (c : k) : LocallyConstant.const _ c ∈ N := by
      rw [hmem, generalizedSteinberg_empty_mk_eq_zero_iff.2 ⟨c, rfl⟩]
      exact zero_mem _
    have htop : N = ⊤ := eq_top_of_orbitFun_mem hϖ hB hN <|
      orbitFun_mem_of_mem hϖ hK hB hN hconst ((hmem f).2 hx) fun c hc ↦
        hx0 (generalizedSteinberg_empty_mk_eq_zero_iff.2 ⟨c, hc⟩)
    refine eq_top_iff.2 fun y _ ↦ ?_
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact (hmem g).1 (htop.ge Submodule.mem_top)
  obtain ⟨v, hv0, -, -⟩ :=
    exists_mem_invariants_iwahori_generalizedSteinberg_empty_atkinLehnerUnitGL_apply_eq_neg k hϖ
  exact
    { exists_pair_ne := ⟨⊥, ⊤, fun h ↦ hv0 <| Subrepresentation.mem_bot.1 <|
        h ▸ Subrepresentation.mem_top⟩
      eq_bot_or_eq_top := fun S ↦ or_iff_not_imp_left.2 (key S) }

/-- **The Steinberg representation of `GL₂` has no spherical vector.** -/
theorem invariants_integralGL_generalizedSteinberg_empty (hK : HasUnitProOrder k 𝓚) :
    invariants ((𝓢t).comp (𝓚).subtype) = ⊥ := by
  have := Subgroup.compactSpace_quotient_of_le
    ((glTitsSystem F 1).subgroupB_le_standardParabolic ∅)
  let q : (locallyConstantRep k _ _ k).IntertwiningMap 𝓢t :=
    { toLinearMap := ((glTitsSystem F 1).steinbergRelations k k ∅).mkQ
      isIntertwining' := fun g ↦ LinearMap.ext fun f ↦
        (TitsSystem.generalizedSteinberg_apply_mk ∅ g f).symm }
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← smoothAverage_apply_of_mem_invariants _ hK hx]
  have hav := (q.res (𝓚).subtype).map_smoothAverage _ hK f
  simp only [IntertwiningMap.coe_res] at hav
  refine hav.symm.trans ?_
  -- The average of `f` over `K` is constant, as `K` is transitive on the projective line.
  set f' := smoothAverage ((locallyConstantRep k _ _ k).comp (𝓚).subtype) hK f
  refine generalizedSteinberg_empty_mk_eq_zero_iff.2 ⟨f' ((1 : GL (Fin 2) F) : GL (Fin 2) F ⧸ _),
    LocallyConstant.ext fun x ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := exists_mem_integralGL_fin_two_mk_eq mem_standardParabolic_empty_iff x
  have h1 := LocallyConstant.congr_fun (smoothAverage_apply_mem_invariants
    ((locallyConstantRep k _ _ k).comp (𝓚).subtype) hK f ⟨a, ha⟩)
    (a : GL (Fin 2) F ⧸ (glTitsSystem F 1).standardParabolic ∅)
  rw [← h1]
  exact (locallyConstantRep_apply_mk a f' a).trans
    (congrArg (fun g : GL (Fin 2) F ↦ f' (g : GL (Fin 2) F ⧸ _)) (inv_mul_cancel a))

/-- **The Iwahori-fixed vectors of the Steinberg representation of `GL₂` are a line.** -/
theorem finrank_invariants_iwahori_generalizedSteinberg_empty (hK : HasUnitProOrder k 𝓚) :
    Module.finrank k (invariants ((𝓢t).comp (𝓘).subtype)) = 1 := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer F
  have := isIrreducible_generalizedSteinberg_empty hK
  obtain ⟨v, hv0, hv, hwv⟩ :=
    exists_mem_invariants_iwahori_generalizedSteinberg_empty_atkinLehnerUnitGL_apply_eq_neg k hϖ
  rw [IsIrreducible.invariants_iwahori_eq_span_singleton (ε := -1) hϖ hK
    (invariants_integralGL_generalizedSteinberg_empty hK)
    hv0 hv (by simpa), finrank_span_singleton hv0]

end Steinberg

end GL2

end TauCeti

namespace Representation

open TauCeti.GL2

variable [Field k] {V : Type*} [AddCommGroup V] [Module k V]
  {ρ : Representation k (GL (Fin 2) F) V}

/-- **The Steinberg representation among the irreducible representations of `GL₂(F)`**, over a
field in which `GL₂(𝒪[F])` has invertible pro-order: it is the only one without nonzero
`GL₂(𝒪[F])`-fixed vector that has a nonzero Iwahori-fixed vector on which the Atkin–Lehner element
of a uniformizer acts by `-1`. -/
theorem IsIrreducible.nonempty_equiv_generalizedSteinberg_empty_iff
    [ρ.IsIrreducible] (hϖ : IsUniformizer F ϖ) (hK : HasUnitProOrder k 𝓚) :
    Nonempty (ρ.Equiv 𝓢t) ↔
      invariants (ρ.comp (𝓚).subtype) = ⊥ ∧
        ∃ v ≠ 0, v ∈ invariants (ρ.comp (𝓘).subtype) ∧ ρ (atkinLehnerUnitGL ϖ) v = -v := by
  obtain ⟨v₀, hv₀, hv₀I, hwv₀⟩ :=
    exists_mem_invariants_iwahori_generalizedSteinberg_empty_atkinLehnerUnitGL_apply_eq_neg k hϖ
  have := isIrreducible_generalizedSteinberg_empty hK
  constructor
  · rintro ⟨e⟩
    refine ⟨(Submodule.eq_bot_iff _).2 fun v hv ↦ EquivLike.injective e ?_, e.symm v₀, ?_,
      by simpa only [Equiv.res_apply] using
        (e.symm.res (𝓘).subtype).apply_mem_invariants_iff.2 hv₀I, ?_⟩
    · rw [map_zero]
      refine (Submodule.eq_bot_iff _).1 (invariants_integralGL_generalizedSteinberg_empty hK) _ ?_
      simpa only [Equiv.res_apply] using
        (e.res (𝓚).subtype).apply_mem_invariants_iff.2 hv
    · exact fun h ↦ hv₀ (e.symm.injective (h.trans (map_zero e.symm).symm))
    · refine (IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap _ v₀).symm.trans ?_
      rw [hwv₀]
      exact map_neg e.symm v₀
  · rintro ⟨hρK, v, hv, hvI, hwv⟩
    exact nonempty_equiv_of_invariants_integralGL_eq_bot_of_atkinLehnerUnitGL_apply_eq_smul
      (ε := -1) hϖ hK hρK (invariants_integralGL_generalizedSteinberg_empty hK) hv hv₀ hvI
      hv₀I (by simpa) (by simpa)

open scoped Classical in
/-- **The Steinberg projector difference, on dimensions.** Let `ρ` be an irreducible representation
of `GL₂(F)` on which the uniformizer `ϖ` acts trivially, over a field in which `GL₂(𝒪[F])` has
invertible pro-order. The dimension of the `-1`-eigenspace of the Atkin–Lehner element on the
Iwahori-fixed vectors of `ρ`, minus the dimension of the `GL₂(𝒪[F])`-fixed vectors, is `1` if `ρ` is
the Steinberg representation, `-1` if `ρ` is trivial, and `0` otherwise. The statement is written
without subtraction. The two dimensions are the ranks of two projectors, onto the vectors on which
the group generated by the Iwahori subgroup and the Atkin–Lehner element acts by its sign character,
and onto the spherical vectors. -/
theorem IsIrreducible.finrank_eigenspace_neg_one_inf_invariants_iwahori_add_eq_finrank_spherical_add
    [ρ.IsIrreducible] (hϖ : IsUniformizer F ϖ) (hK : HasUnitProOrder k 𝓚)
    (hρ : ρ (GeneralLinearGroup.scalar (Fin 2) ϖ) = 1) :
    Module.finrank k ↥(Module.End.eigenspace (ρ (atkinLehnerUnitGL ϖ)) (-1) ⊓
        invariants (ρ.comp (𝓘).subtype)) + (if ρ.IsTrivial then 1 else 0) =
      Module.finrank k (invariants (ρ.comp (𝓚).subtype)) +
        (if Nonempty (ρ.Equiv 𝓢t) then 1 else 0) := by
  set E := Module.End.eigenspace (ρ (atkinLehnerUnitGL ϖ)) (-1) ⊓ invariants (ρ.comp (𝓘).subtype)
  have hE (x : V) : x ∈ E ↔ x ∈ invariants (ρ.comp (𝓘).subtype) ∧
      ρ (atkinLehnerUnitGL ϖ) x = -x := by
    rw [Submodule.mem_inf, Module.End.mem_eigenspace_iff, neg_one_smul, and_comm]
  have hSt := IsIrreducible.nonempty_equiv_generalizedSteinberg_empty_iff (ρ := ρ) hϖ hK
  by_cases hρK : invariants (ρ.comp (𝓚).subtype) = ⊥
  · have hnt : ¬ ρ.IsTrivial := fun h ↦ by
      have := IsIrreducible.nontrivial ‹ρ.IsIrreducible›
      exact bot_ne_top (hρK.symm.trans (invariants_eq_top _))
    rw [hρK, finrank_bot, ite_eq_right hnt]
    by_cases hE0 : E = ⊥
    · rw [hE0, finrank_bot, ite_eq_right]
      rw [hSt]
      rintro ⟨-, v, hv0, hv⟩
      exact hv0 ((Submodule.eq_bot_iff _).1 hE0 v ((hE v).2 hv))
    · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hE0
      have hv' := (hE v).1 hv
      have hI := IsIrreducible.invariants_iwahori_eq_span_singleton (ε := -1) hϖ hK hρK hv0 hv'.1
        (by simpa using hv'.2)
      have hEs : E = k ∙ v :=
        le_antisymm (inf_le_right.trans hI.le) ((Submodule.span_singleton_le_iff_mem _ _).2 hv)
      rw [hEs, finrank_span_singleton hv0, ite_eq_left (hSt.2 ⟨hρK, v, hv0, hv'⟩)]
  · rw [ite_eq_right fun h ↦ hρK (hSt.1 h).1, add_zero]
    by_cases ht : ρ.IsTrivial
    · have hE0 : E = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx ↦ by
        have h1 := ((hE x).1 hx).2
        rw [isTrivial_apply, eq_neg_iff_add_eq_zero, ← two_smul k] at h1
        exact (smul_eq_zero.1 h1).resolve_left hK.isUnit_two_of_integralGL_fin_two.ne_zero
      have hKtop : invariants (ρ.comp (𝓚).subtype) = ⊤ := invariants_eq_top _
      have hinv : ρ.invariants ≠ ⊥ := by
        rw [invariants_eq_top, ← hKtop]
        exact hρK
      rw [hE0, finrank_bot, ite_eq_left ht, hKtop, finrank_top,
        IsIrreducible.finrank_eq_one_of_invariants_ne_bot ‹_› hinv]
    · rw [IsIrreducible.finrank_eigenspace_neg_one_inf_invariants_iwahori_eq_finrank_spherical
        hϖ hK hρ hρK ht, ite_eq_right ht, add_zero]

end Representation
