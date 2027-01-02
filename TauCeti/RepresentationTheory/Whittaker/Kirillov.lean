/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.LastColumn
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Stable
public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactInduction
public import TauCeti.RepresentationTheory.Whittaker.Model
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.Topology.Algebra.AddChar
import TauCeti.Topology.Algebra.Group.Quotient.Compact
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Stable
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Corner
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Nonarchimedean
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.LocallyConstant.SeparatesPoints

/-!
# The Kirillov model contains the compactly induced Whittaker functions

Let `F` be a nonarchimedean local field, `ψ ≠ 1` an additive character of `F`, and `ρ` a smooth
representation of `GLₙ(F)` with a nonzero Whittaker functional `ℓ` for `ψ`. For `1 ≤ m < n` the
Whittaker functions `W_v(g) = ℓ (ρ g v)` restrict to functions `g ↦ W_v(diag(g, I))` on `GLₘ(F)`
that transform on the left under the group `Nₘ` of upper unitriangular matrices by the character
`ψ_N` attached to `ψ`. This file proves that every function in the compact induction
`c-Ind_{Nₘ}^{GLₘ} ψ_N`, that is, every locally constant function with this transformation law and
compact support modulo `Nₘ`, is such a restriction
(`Representation.exists_whittakerMap_stabilizeGL_eq`). For `m = n - 1` the restrictions form the
Kirillov model of `ρ`, when `ρ` is irreducible. No admissibility or irreducibility is needed, and
the coefficients may be any field.

The theorem gives Whittaker functions with prescribed values near the identity. It is the source of
the test vectors for which the local Rankin–Selberg integrals are `1`.

## The argument

The unipotent matrix `u(y)` with last column `y` in `GLₘ₊₁(F)` acts on restrictions to `GLₘ(F)` by
multiplication by `g ↦ ψ(eₘ g ⬝ y)`, where `eₘ g` is the last row of `g`
(`Representation.whittakerMap_apply_stabilizeGL_leftCornerGL_one`). Since `v` is fixed by `u(y)` for
small `y`, the last row is bounded on the support of `W_v`, and on a compact set of rows linear
combinations of the characters `ψ(· ⬝ y)` interpolate the indicator of every clopen set. So the
restrictions are stable under multiplication by `1_C(eₘ g)` for clopen sets `C` of rows
(`Representation.exists_whittakerMap_stabilizeGL_eq_indicator_mul`).

It therefore suffices to find, for each `f` in the compact induction and each `g₀`, a vector whose
Whittaker function agrees with `f` at all `g` whose last row is close to that of `g₀`. Such `g`
are of the form `p g₀ k` with `k` close to `1` and `p` a matrix with last row `(0, …, 0, 1)`, and
`k` can be ignored by smoothness. On the matrices `p` the problem is the same one for `GLₘ₋₁`, with
`a ↦ f(diag(a, 1) g₀)` in place of `f`, so it is solved by induction on `m`.

## Main results

* `Representation.whittakerMap_apply_stabilizeGL_mul_left`: the transformation law of the
  restriction of a Whittaker function to a smaller general linear group.
* `Representation.whittakerMap_apply_stabilizeGL_leftCornerGL_one`: modulation by the last row.
* `Representation.exists_isCompact_row_mem_of_whittakerMap_stabilizeGL_ne_zero`: the last row is
  bounded on the support.
* `Representation.exists_whittakerMap_stabilizeGL_eq_indicator_mul`: cutting off along a clopen set
  of last rows.
* `Representation.exists_whittakerMap_stabilizeGL_eq`: every function in the compact induction is
  the restriction of a Whittaker function.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group GL(n, F), where F is a local
  non-Archimedean field*, Russian Math. Surveys 31:3 (1976), 1–68, §5.
* I. M. Gelfand and D. A. Kazhdan, *Representations of the group GL(n, K), where K is a local
  field*, in *Lie Groups and their Representations*, Halsted (1975), 95–118.
* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GLₙ*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 6.
-/

public section

open Matrix Module Set ValuativeRel TauCeti TauCeti.UpperUnitriangularGroup
open scoped Topology

namespace Representation

section Ring

variable {R k V : Type*} [Ring R] [CommRing k] [AddCommGroup V] [Module k V] {m n : ℕ}
  {ρ : Representation k (GL (Fin (n + 1)) R) V} {ψ : AddChar R kˣ}

/-- The restriction of a Whittaker function of `GLₙ₊₁(R)` to `GLₘ₊₁(R)`, embedded by
`g ↦ diag(g, 1)`, transforms on the left under the unitriangular matrices of `GLₘ₊₁(R)` by the
character attached to `ψ`. -/
theorem whittakerMap_apply_stabilizeGL_mul_left (h : m + 1 ≤ n + 1)
    (ℓ : ρ.whittakerFunctionals ψ) (v : V) (u : upperUnitriangularGroup (Fin (m + 1)) R)
    (g : GL (Fin (m + 1)) R) :
    (whittakerMap ℓ v).val (stabilizeGL R h (u * g)) =
      adjacentChar ψ 1 u * (whittakerMap ℓ v).val (stabilizeGL R h g) := by
  have hu := adjacentChar_stabilizeGL h ψ 1 u
  rw [map_mul, whittakerMap_apply_mul_left ℓ v
    (stabilizeGL_mem_upperUnitriangularGroup h u.property)]
  rw [adjacentChar_apply] at hu
  congr 2
  simpa using hu

/-- **Modulation by the last row.** Translating `v` by the unipotent matrix `L(1, y)` with last
column `y` in `GLₘ₊₂(R)` multiplies the restriction of its Whittaker function to `GLₘ₊₁(R)` by
`ψ` of the product of the last row of `g` with `y`. -/
theorem whittakerMap_apply_stabilizeGL_leftCornerGL_one (h : m + 1 < n + 1)
    (ℓ : ρ.whittakerFunctionals ψ) (v : V) (y : Fin (m + 1) → R) (g : GL (Fin (m + 1)) R) :
    (whittakerMap ℓ (ρ (stabilizeGL R h (leftCornerGL 1 y)) v)).val (stabilizeGL R h.le g) =
      ψ (g.val.row (Fin.last m) ⬝ᵥ y) * (whittakerMap ℓ v).val (stabilizeGL R h.le g) := by
  have hu := adjacentChar_lastColumnEquiv ψ 1 (1, g.val *ᵥ y)
  have hmul : leftCornerGL g 0 * leftCornerGL 1 y =
      (lastColumnEquiv (1, g.val *ᵥ y) : GL (Fin (m + 2)) R) * leftCornerGL g 0 := by simp
  rw [← whittakerMap_apply_mul_right, ← stabilizeGL_stabilizeGL (Nat.le_succ (m + 1)) h g,
    ← leftCornerGL_zero, ← map_mul, hmul, whittakerMap_apply_stabilizeGL_mul_left, hu, map_one,
    one_mul, Pi.one_apply, one_mul]
  -- an entry of `g *ᵥ y` is by definition the product of a row of `g` with `y`
  rfl

end Ring

section LocalField

variable {F k V : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [AddCommGroup V] {m n : ℕ}

/-- **The last row is bounded on the support.** For a vector `v` of a smooth representation, the
last rows of the matrices `g ∈ GLₘ₊₁(F)` with `W_v(diag(g, I)) ≠ 0` lie in a compact set, which does
not depend on the Whittaker functional. -/
theorem exists_isCompact_row_mem_of_whittakerMap_stabilizeGL_ne_zero [CommRing k]
    [NoZeroDivisors k] [Module k V] {ρ : Representation k (GL (Fin (n + 1)) F) V} [IsSmooth ρ]
    {ψ : AddChar F kˣ} (h : m + 1 < n + 1) (hψ : ψ ≠ 1) (v : V) :
    ∃ S : Set (Fin (m + 1) → F), IsCompact S ∧ ∀ (ℓ : ρ.whittakerFunctionals ψ)
      (g : GL (Fin (m + 1)) F), (whittakerMap ℓ v).val (stabilizeGL F h.le g) ≠ 0 →
        g.val.row (Fin.last m) ∈ S := by
  obtain ⟨a, ha⟩ := AddChar.ne_one_iff.1 hψ
  have hcont : Continuous fun y : Fin (m + 1) → F ↦ stabilizeGL F h (leftCornerGL 1 y) :=
    (continuous_stabilizeGL h).comp (continuous_const.leftCornerGL continuous_id)
  have hU : {y | ρ (stabilizeGL F h (leftCornerGL 1 y)) v = v} ∈ 𝓝 (0 : Fin (m + 1) → F) :=
    ((IsSmooth.isOpen_stabilizer (ρ := ρ) v).preimage hcont).mem_nhds (by simp)
  -- a scalar `c ≠ 0` such that `U` contains the vectors with entries of valuation at most `v c`
  obtain ⟨c, hc, hcU⟩ : ∃ c : F, c ≠ 0 ∧ ∀ i b, valuation F b ≤ valuation F c →
      ρ (stabilizeGL F h (leftCornerGL 1 (Pi.single i b))) v = v := by
    have hi (i : Fin (m + 1)) : ∀ᶠ b in 𝓝 (0 : F),
        ρ (stabilizeGL F h (leftCornerGL 1 (Pi.single i b))) v = v :=
      ((continuous_single i).tendsto' (0 : F) 0 (Pi.single_zero i)).eventually hU
    obtain ⟨j, -, hj⟩ := (hasBasis_nhds_zero_valuation_le_uniformizer_zpow F).mem_iff.1
      (Filter.eventually_all.2 hi)
    obtain ⟨c, hc⟩ := valuation_surjective (uniformizer F ^ j)
    exact ⟨c, (valuation F).ne_zero_iff.1 (hc ▸ (zpow_pos uniformizer_pos j).ne'),
      fun i b hb ↦ hj (hc ▸ hb) i⟩
  refine ⟨Set.univ.pi fun _ ↦ {x | valuation F x ≤ valuation F (a / c)},
    isCompact_univ_pi fun _ ↦ IsNonarchimedeanLocalField.isCompact_closedBall F _,
    fun ℓ g hg i _ ↦ ?_⟩
  by_contra hi
  replace hi : valuation F (a / c) < valuation F (g.val (Fin.last m) i) := not_le.1 hi
  have hgi : g.val (Fin.last m) i ≠ 0 := by
    intro h0
    simp [h0] at hi
  have hb : valuation F (a / g.val (Fin.last m) i) ≤ valuation F c := by
    have hc' : 0 < valuation F c := (valuation F).pos_iff.2 hc
    have hgi' : 0 < valuation F (g.val (Fin.last m) i) := (valuation F).pos_iff.2 hgi
    rw [map_div₀, div_lt_iff₀ hc'] at hi
    rw [map_div₀, div_le_iff₀ hgi', mul_comm]
    exact hi.le
  have key := whittakerMap_apply_stabilizeGL_leftCornerGL_one h ℓ v
    (Pi.single i (a / g.val (Fin.last m) i)) g
  rw [hcU i _ hb] at key
  refine ha (Units.ext ?_)
  have := (mul_eq_right₀ hg).1 key.symm
  simpa [mulVec_single, div_eq_mul_inv, mul_left_comm, hgi] using this

variable [Field k] [Module k V] {ρ : Representation k (GL (Fin (n + 1)) F) V} {ψ : AddChar F kˣ}

/-- The function `x ↦ ψ (x ⬝ᵥ y)` on rows, as a locally constant function. -/
private def rowChar (hψ : IsLocallyConstant ψ) (y : Fin m → F) :
    LocallyConstant (Fin m → F) k where
  toFun x := (ψ (x ⬝ᵥ y) : k)
  isLocallyConstant := (hψ.comp_continuous (continuous_id.dotProduct continuous_const)).comp
    Units.val

/-- The characters `x ↦ ψ (x ⬝ᵥ y)` generate an algebra separating the rows. -/
private theorem separatesPoints_adjoin_range_rowChar (hψ : IsLocallyConstant ψ) (hψ1 : ψ ≠ 1) :
    ((⇑) '' (Algebra.adjoin k (range (rowChar (m := m) hψ)) :
      Set (LocallyConstant (Fin m → F) k))).SeparatesPoints := by
  intro x x' hxx'
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hxx'
  obtain ⟨a, ha⟩ := AddChar.ne_one_iff.1 hψ1
  refine ⟨_, ⟨_, Algebra.subset_adjoin ⟨Pi.single i (a / (x i - x' i)), rfl⟩, rfl⟩, fun h ↦ ha ?_⟩
  have h' : ψ (x i * (a / (x i - x' i))) = ψ (x' i * (a / (x i - x' i))) :=
    Units.ext (by simpa [rowChar] using h)
  have hxi := sub_ne_zero.2 hi
  have hax : a = x i * (a / (x i - x' i)) - x' i * (a / (x i - x' i)) := by field_simp
  rw [hax, AddChar.map_sub_eq_div, h', div_self']

/-- **Cutting off along the last row.** For a clopen set `C` of rows, the product of `1_C` of the
last row of `g` with the restriction `g ↦ W_v(diag(g, I))` of a Whittaker function to `GLₘ₊₁(F)` is
again the restriction of a Whittaker function `W_{v'}`. The vector `v'` does not depend on the
Whittaker functional. -/
theorem exists_whittakerMap_stabilizeGL_eq_indicator_mul [IsSmooth ρ] (h : m + 1 < n + 1)
    (hψ : ψ ≠ 1) (v : V) {C : Set (Fin (m + 1) → F)} (hC : IsClopen C) :
    ∃ v' : V, ∀ (ℓ : ρ.whittakerFunctionals ψ) (g : GL (Fin (m + 1)) F),
      (whittakerMap ℓ v').val (stabilizeGL F h.le g) =
        C.indicator 1 (g.val.row (Fin.last m)) * (whittakerMap ℓ v).val (stabilizeGL F h.le g) := by
  by_cases hgen : ρ.IsWhittakerGeneric ψ
  swap
  · rw [isWhittakerGeneric_iff_ne_bot, not_not, Submodule.eq_bot_iff] at hgen
    exact ⟨v, fun ℓ g ↦ by simp [hgen ℓ ℓ.property]⟩
  have : NeZero n := ⟨by omega⟩
  have hψl : IsLocallyConstant ψ :=
    AddChar.isLocallyConstant_of_setOf_eq_one_mem_nhds_zero hgen.eventually_apply_eq_one
  -- multiplication by a function in the algebra of the characters `x ↦ ψ (x ⬝ᵥ y)`
  have key (f : LocallyConstant (Fin (m + 1) → F) k)
      (hf : f ∈ Algebra.adjoin k (range (rowChar hψl))) (w : V) :
      ∃ w' : V, ∀ (ℓ : ρ.whittakerFunctionals ψ) (g : GL (Fin (m + 1)) F),
        (whittakerMap ℓ w').val (stabilizeGL F h.le g) =
          f (g.val.row (Fin.last m)) * (whittakerMap ℓ w).val (stabilizeGL F h.le g) := by
    induction hf using Algebra.adjoin_induction generalizing w with
    | mem f hf =>
      obtain ⟨y, rfl⟩ := hf
      exact ⟨_, fun ℓ g ↦ whittakerMap_apply_stabilizeGL_leftCornerGL_one h ℓ w y g⟩
    | algebraMap c => exact ⟨c • w, fun ℓ g ↦ by simp⟩
    | add f₁ f₂ _ _ h₁ h₂ =>
      obtain ⟨w₁, e₁⟩ := h₁ w
      obtain ⟨w₂, e₂⟩ := h₂ w
      exact ⟨w₁ + w₂, fun ℓ g ↦ by
        rw [map_add, Submodule.coe_add, Pi.add_apply, e₁, e₂, add_apply, add_mul]⟩
    | mul f₁ f₂ _ _ h₁ h₂ =>
      obtain ⟨w₂, e₂⟩ := h₂ w
      obtain ⟨w₁, e₁⟩ := h₁ w₂
      exact ⟨w₁, fun ℓ g ↦ by rw [e₁, e₂, mul_apply, mul_assoc]⟩
  obtain ⟨S, hS, hSv⟩ :=
    exists_isCompact_row_mem_of_whittakerMap_stabilizeGL_ne_zero (ρ := ρ) h hψ v
  obtain ⟨f, hfA, hf⟩ := LocallyConstant.exists_mem_subalgebra_eqOn_indicator_of_separatesPoints
    (separatesPoints_adjoin_range_rowChar hψl hψ) hS hC
  obtain ⟨v', hv'⟩ := key f hfA v
  refine ⟨v', fun ℓ g ↦ ?_⟩
  rw [hv']
  by_cases hg : (whittakerMap ℓ v).val (stabilizeGL F h.le g) = 0
  · simp [hg]
  · rw [hf (hSv ℓ g hg)]

/-- Right translation by `g₀` followed by restriction along `a ↦ L(a, 0)` carries compactly induced
Whittaker functions of `GLₘ₊₂` to compactly induced Whittaker functions of `GLₘ₊₁`. -/
private theorem exists_mem_compactInduction_leftCornerGL_mul
    {f : (ofLinearCharacter (adjacentChar ψ 1)).coindV
      (upperUnitriangularGroup (Fin (m + 2)) F).subtype}
    (hf : f ∈ (ofLinearCharacter (adjacentChar ψ 1)).compactInduction)
    (g₀ : GL (Fin (m + 2)) F) :
    ∃ f' ∈ (ofLinearCharacter (adjacentChar ψ 1)).compactInduction
        (H := upperUnitriangularGroup (Fin (m + 1)) F),
      ∀ a, f'.val a = f.val (leftCornerGL a 0 * g₀) := by
  have hcov (u : upperUnitriangularGroup (Fin (m + 2)) F) (g : GL (Fin (m + 2)) F) :
      f.val (u * g) = adjacentChar ψ 1 u * f.val g := by
    simpa [Units.smul_def] using f.property u g
  let f' : (ofLinearCharacter (adjacentChar ψ 1)).coindV
      (upperUnitriangularGroup (Fin (m + 1)) F).subtype :=
    ⟨fun a ↦ f.val (leftCornerGL a 0 * g₀), mem_coindV.2 fun u a ↦ by
      have h1 := adjacentChar_lastColumnEquiv ψ 1 (u, 0)
      have h2 := hcov (lastColumnEquiv (u, 0)) (leftCornerGL a 0 * g₀)
      rw [h1, coe_lastColumnEquiv, ← mul_assoc, leftCornerGL_mul_leftCornerGL] at h2
      simpa [Units.smul_def] using h2⟩
  obtain ⟨hfs, hfc⟩ := mem_compactInduction_iff.1 hf
  have hf's : f' ∈ ((ofLinearCharacter (adjacentChar ψ 1)).coind
      (upperUnitriangularGroup (Fin (m + 1)) F).subtype).smoothVectors := by
    rw [mem_smoothVectors_coind_iff] at hfs ⊢
    have hc : Continuous fun b ↦ g₀⁻¹ * leftCornerGL b (0 : Fin (m + 1) → F) * g₀ := by fun_prop
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
      ((hfs.preimage hc).mem_nhds (by simp [one_mem]))
      fun b hb ↦ mem_rightTranslationStabilizer.2 fun a ↦ ?_)
    have h := mem_rightTranslationStabilizer.1 hb (leftCornerGL a 0 * g₀)
    have he : leftCornerGL a 0 * g₀ * (g₀⁻¹ * leftCornerGL b 0 * g₀) =
        leftCornerGL (a * b) 0 * g₀ := by
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel_right, leftCornerGL_mul_leftCornerGL]
      simp
    exact (congrArg f.val he).symm.trans h
  refine ⟨f', mem_compactInduction_iff.2 ⟨hf's, ?_⟩, fun a ↦ rfl⟩
  -- the support of `f` is covered by a compact set `L`, which meets the corner matrices in a
  -- compact set of blocks
  obtain ⟨L, hL, hfL⟩ := QuotientGroup.exists_isCompact_subset_image_mk hfc
  have hP := isClosedEmbedding_uncurry_leftCornerGL.isCompact_preimage
    ((hL.image continuous_inv).image (continuous_mul_const g₀⁻¹))
  refine (((hP.image continuous_fst).image continuous_inv).image
    (QuotientGroup.continuous_mk (N := upperUnitriangularGroup (Fin (m + 1)) F))).of_isClosed_subset
      (isClosed_coindSupport_of_mem_smoothVectors hf's) ?_
  rw [coindSupport_def]
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨l, hl, hla⟩ := hfL (coindSupport_mk_inv_mem_iff.2 ha)
  obtain ⟨⟨u, y⟩, hp⟩ := lastColumnEquiv.surjective ⟨_, QuotientGroup.eq.1 hla⟩
  have hp' : l⁻¹ * g₀⁻¹ = leftCornerGL (u.val * a) y := by
    have h := congrArg Subtype.val hp
    rw [coe_lastColumnEquiv] at h
    have h' : leftCornerGL (u.val * a) y = leftCornerGL u.val y * leftCornerGL a 0 := by simp
    rw [h', h]
    group
  refine ⟨_, ⟨u.val * a, ⟨(u.val * a, y), ⟨_, ⟨l, hl, rfl⟩, hp'⟩, rfl⟩, rfl⟩, ?_⟩
  exact QuotientGroup.eq.2 (by simp)

/-- **The local step.** Let `f` be right invariant under an open subgroup, and let `W_w` agree with
`f` on the matrices `p g₀` with `p` a left corner matrix. Then there is a clopen set `C` of rows
containing the last row of `g₀` such that the product of `f` with `1_C` of the last row is the
restriction of a Whittaker function. -/
private theorem exists_isClopen_exists_whittakerMap_stabilizeGL_eq [IsSmooth ρ]
    (h : m + 1 < n + 1) (hψ : ψ ≠ 1) (ℓ : ρ.whittakerFunctionals ψ)
    {f : GL (Fin (m + 1)) F → k}
    (hf : IsOpen (rightTranslationStabilizer f : Set (GL (Fin (m + 1)) F)))
    {g₀ : GL (Fin (m + 1)) F} {w : V}
    (hw : ∀ p ∈ range (Function.uncurry
      (leftCornerGL : GL (Fin m) F → (Fin m → F) → GL (Fin (m + 1)) F)),
        (whittakerMap ℓ w).val (stabilizeGL F h.le (p * g₀)) = f (p * g₀)) :
    ∃ C : Set (Fin (m + 1) → F), IsClopen C ∧ g₀.val.row (Fin.last m) ∈ C ∧ ∃ v : V, ∀ g,
      (whittakerMap ℓ v).val (stabilizeGL F h.le g) =
        C.indicator 1 (g.val.row (Fin.last m)) * f g := by
  let K : Set (GL (Fin (m + 1)) F) :=
    rightTranslationStabilizer f ∩ stabilizeGL F h.le ⁻¹' (ρ.stabilizer w)
  have hK : IsOpen K :=
    hf.inter ((IsSmooth.isOpen_stabilizer w).preimage (continuous_stabilizeGL h.le))
  have hrow : (fun g : GL (Fin (m + 1)) F ↦ g.val.row (Fin.last m)) '' ((g₀ * ·) '' K) ∈
      𝓝 (g₀.val.row (Fin.last m)) :=
    (GeneralLinearGroup.isOpenMap_row _ _ (isOpenMap_mul_left g₀ _ hK)).mem_nhds
      ⟨g₀, ⟨1, ⟨one_mem _, by simp⟩, mul_one _⟩, rfl⟩
  obtain ⟨C, hC, hgC, hCK⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.1 hrow
  obtain ⟨v, hv⟩ := exists_whittakerMap_stabilizeGL_eq_indicator_mul (ρ := ρ) h hψ w hC
  refine ⟨C, hC, hgC, v, fun g ↦ ?_⟩
  rw [hv]
  by_cases hg : g.val.row (Fin.last m) ∈ C
  swap
  · simp [hg]
  obtain ⟨_, ⟨x, ⟨hxf, hxw⟩, rfl⟩, hxg⟩ := hCK hg
  -- `g = p g₀ x` with `p` a corner matrix and `x` in the small subgroup
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ range (Function.uncurry
      (leftCornerGL : GL (Fin m) F → (Fin m → F) → GL (Fin (m + 1)) F)), g = p * g₀ * x :=
    ⟨g * (g₀ * x)⁻¹, mul_inv_mem_range_uncurry_leftCornerGL_iff.2 (congrFun hxg), by group⟩
  rw [mem_rightTranslationStabilizer.1 hxf, ← hw p hp, map_mul _ _ x, whittakerMap_apply_mul_right,
    mem_stabilizer.1 hxw]

/-- **Gluing.** If for every `g₀` a compactly induced `f` agrees with the restriction of some
Whittaker function on the matrices `p g₀` with `p` a left corner matrix, then `f` is itself the
restriction of a Whittaker function. -/
private theorem exists_whittakerMap_stabilizeGL_eq_of_forall [IsSmooth ρ]
    (h : m + 1 < n + 1) (hψ : ψ ≠ 1) (ℓ : ρ.whittakerFunctionals ψ)
    {f : (ofLinearCharacter (k := k) (adjacentChar ψ 1)).coindV
      (upperUnitriangularGroup (Fin (m + 1)) F).subtype}
    (hf : f ∈ (ofLinearCharacter (k := k) (adjacentChar ψ 1)).compactInduction)
    (hloc : ∀ g₀ : GL (Fin (m + 1)) F, ∃ w : V, ∀ p ∈ range (Function.uncurry
      (leftCornerGL : GL (Fin m) F → (Fin m → F) → GL (Fin (m + 1)) F)),
        (whittakerMap ℓ w).val (stabilizeGL F h.le (p * g₀)) = f.val (p * g₀)) :
    ∃ v : V, ∀ g, (whittakerMap ℓ v).val (stabilizeGL F h.le g) = f.val g := by
  let σ : Representation k (upperUnitriangularGroup (Fin (m + 1)) F) k :=
    ofLinearCharacter (adjacentChar ψ 1)
  have hrow (x y : GL (Fin (m + 1)) F)
      (hxy : QuotientGroup.leftRel (upperUnitriangularGroup (Fin (m + 1)) F) x y) :
      (x⁻¹ : GL (Fin (m + 1)) F).val.row (Fin.last m) =
        (y⁻¹ : GL (Fin (m + 1)) F).val.row (Fin.last m) := by
    have h := row_coe_mul_of_isTop ⟨_, QuotientGroup.leftRel_apply.1 hxy⟩ y⁻¹.val Fin.le_last
    rwa [← Units.val_mul, mul_inv_cancel_right] at h
  let r : GL (Fin (m + 1)) F ⧸ upperUnitriangularGroup (Fin (m + 1)) F → Fin (m + 1) → F :=
    Quotient.lift (fun x ↦ (x⁻¹ : GL (Fin (m + 1)) F).val.row (Fin.last m)) hrow
  have hinv : Continuous fun x : GL (Fin (m + 1)) F ↦ (x⁻¹ : GL (Fin (m + 1)) F).val :=
    Units.continuous_coe_inv
  have hr : Continuous r := Continuous.quotient_lift
    (continuous_pi fun j ↦ hinv.matrix_elem (Fin.last m) j) hrow
  let S : AddSubgroup σ.compactInduction.toSubmodule :=
    { carrier := {f | ∃ v : V, ∀ g, (whittakerMap ℓ v).val (stabilizeGL F h.le g) = f.val.val g}
      zero_mem' := ⟨0, fun g ↦ by simp⟩
      add_mem' := fun ⟨v, hv⟩ ⟨w, hw⟩ ↦ ⟨v + w, fun g ↦ by simp_all⟩
      neg_mem' := fun ⟨v, hv⟩ ↦ ⟨-v, fun g ↦ by simp_all⟩ }
  have h𝒰 : ∀ U ∈ {U | ∃ C, IsClopen C ∧ r ⁻¹' C = U}, IsClopen U := by
    rintro _ ⟨C, hC, rfl⟩
    exact hC.preimage hr
  suffices (⟨f, hf⟩ : σ.compactInduction.toSubmodule) ∈ S from this
  have hind {C : Set (Fin (m + 1) → F)} (hC : IsClopen C) (f : σ.compactInduction.toSubmodule)
      (g : GL (Fin (m + 1)) F) : (σ.compactInductionIndicator (hC.preimage hr) f).val.val g =
        C.indicator 1 (g.val.row (Fin.last m)) * f.val.val g := by
    have hrg : r ((g⁻¹ : GL (Fin (m + 1)) F) :
        GL (Fin (m + 1)) F ⧸ upperUnitriangularGroup (Fin (m + 1)) F) = g.val.row (Fin.last m) :=
      congrArg (fun x : GL (Fin (m + 1)) F ↦ x.val.row (Fin.last m)) (inv_inv g)
    by_cases hg : g.val.row (Fin.last m) ∈ C
    · rw [compactInductionIndicator_apply_of_mem _ _ (by rwa [mem_preimage, hrg])]
      simp [hg]
    · rw [compactInductionIndicator_apply_of_notMem _ _ (by rwa [mem_preimage, hrg])]
      simp [hg]
  refine mem_of_forall_exists_compactInductionIndicator_mem h𝒰 ?_ ?_
  · rintro _ ⟨C, hC, rfl⟩ f ⟨v, hv⟩
    obtain ⟨v', hv'⟩ := exists_whittakerMap_stabilizeGL_eq_indicator_mul (ρ := ρ) h hψ v hC
    exact ⟨v', fun g ↦ by rw [hv', hv, hind hC]⟩
  · intro y hy
    rw [coindSupport_def] at hy
    obtain ⟨g₀, -, rfl⟩ := hy
    obtain ⟨w, hw⟩ := hloc g₀
    obtain ⟨C, hC, hgC, v, hv⟩ := exists_isClopen_exists_whittakerMap_stabilizeGL_eq h hψ ℓ
      (mem_smoothVectors_coind_iff.1 (mem_compactInduction_iff.1 hf).1) hw
    refine ⟨_, ⟨C, hC, rfl⟩, ?_, v, fun g ↦ by rw [hv, hind hC]⟩
    simpa [r] using hgC

/-- **The Kirillov model contains the compactly induced Whittaker functions.** Let `ℓ` be a nonzero
Whittaker functional, for a character `ψ ≠ 1`, of a smooth representation of `GLₙ₊₁(F)`, and let
`m < n`. Every function `f` in the compact induction of `ψ_N` from the upper unitriangular matrices
to `GLₘ₊₁(F)` is the restriction `g ↦ W_v(diag(g, I))` of the Whittaker function of some vector
`v`. -/
theorem exists_whittakerMap_stabilizeGL_eq [IsSmooth ρ] (h : m + 1 < n + 1) (hψ : ψ ≠ 1)
    {ℓ : ρ.whittakerFunctionals ψ} (hℓ : ℓ ≠ 0)
    {f : (ofLinearCharacter (k := k) (adjacentChar ψ 1)).coindV
      (upperUnitriangularGroup (Fin (m + 1)) F).subtype}
    (hf : f ∈ (ofLinearCharacter (k := k) (adjacentChar ψ 1)).compactInduction) :
    ∃ v : V, ∀ g, (whittakerMap ℓ v).val (stabilizeGL F h.le g) = f.val g := by
  induction m with
  | zero =>
    refine exists_whittakerMap_stabilizeGL_eq_of_forall h hψ ℓ hf fun g₀ ↦ ?_
    obtain ⟨v, hv⟩ : ∃ v, (ℓ : Dual k V) v = f.val g₀ :=
      LinearMap.surjective (fun h0 ↦ hℓ (Subtype.ext h0)) _
    refine ⟨ρ (stabilizeGL F h.le g₀)⁻¹ v, ?_⟩
    rintro _ ⟨⟨a, y⟩, rfl⟩
    have h1 : Function.uncurry leftCornerGL (a, y) = (1 : GL (Fin (0 + 1)) F) := by
      rw [Subsingleton.elim a 1, Subsingleton.elim y 0]
      exact leftCornerGL_one_zero
    simp [h1, hv]
  | succ m ih =>
    refine exists_whittakerMap_stabilizeGL_eq_of_forall h hψ ℓ hf fun g₀ ↦ ?_
    obtain ⟨f', hf', hff'⟩ := exists_mem_compactInduction_leftCornerGL_mul hf g₀
    obtain ⟨v, hv⟩ := ih (Nat.lt_of_succ_lt h) hf'
    refine ⟨ρ (stabilizeGL F h.le g₀)⁻¹ v, ?_⟩
    rintro _ ⟨⟨a, y⟩, rfl⟩
    have hay : Function.uncurry leftCornerGL (a, y) =
        (lastColumnEquiv (1, y) : GL (Fin (m + 2)) F) * leftCornerGL a 0 := by simp
    have h1 := whittakerMap_apply_stabilizeGL_mul_left h.le ℓ v (lastColumnEquiv (1, y))
      (leftCornerGL a 0)
    have h2 : f.val (lastColumnEquiv (1, y) * (leftCornerGL a 0 * g₀)) =
        adjacentChar ψ 1 (lastColumnEquiv (1, y)) * f.val (leftCornerGL a 0 * g₀) := by
      simpa [Units.smul_def] using f.property (lastColumnEquiv (1, y)) (leftCornerGL a 0 * g₀)
    rw [← whittakerMap_apply_mul_right, map_mul, mul_inv_cancel_right, hay, h1, mul_assoc, h2,
      ← hff', ← hv, leftCornerGL_zero, stabilizeGL_stabilizeGL]

end LocalField

end Representation
