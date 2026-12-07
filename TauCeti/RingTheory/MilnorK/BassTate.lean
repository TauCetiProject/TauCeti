/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorK.PolynomialFiltration.GradedPiece
public import TauCeti.RingTheory.MilnorK.Grading
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.Data.DFinsupp.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Support

/-!
# The Bass–Tate exact sequence for a rational function field

Let `F` be a field and `n : ℕ`. The **Bass–Tate (Milnor) exact sequence** is the split short
exact sequence

`0 → K_{n+1}ᴹ(F) → K_{n+1}ᴹ(F(t)) → ⊕_π K_nᴹ(F[t]/(π)) → 0`,

where `π` runs over the monic irreducible polynomials, that is over the finite places of `F(t)`,
the first map is induced by the inclusion of the constants, and the second is the family of
residues `∂_π` (`TauCeti.MilnorK.ratFuncResidue`). The place at infinity is not among the
summands. The sequence is split by the leading-coefficient specialization
`λ : K_*ᴹ(F(t)) → K_*ᴹ(F)` (`TauCeti.MilnorK.leadingCoeffSpecialization`).

Every rational function has nonzero order at only finitely many finite places, and `∂_π` kills the
symbols whose entries are units at `π`, so every class has nonzero residue at only finitely many
`π`. This makes the residues into one map to the direct sum
(`TauCeti.MilnorK.ratFuncTotalResidue`).

Exactness is Milnor's induction along the polynomial filtration `L_d` of `K_{n+1}ᴹ(F(t))`
(`TauCeti.MilnorK.polynomialFiltration`), which exhausts `K_{n+1}ᴹ(F(t))` and starts with the image
`L_0` of `K_{n+1}ᴹ(F)`. On the graded piece `L_{d+1} / L_d` the residues at the monic irreducible
polynomials of degree `d + 1` are an isomorphism onto their direct sum
(`TauCeti.MilnorK.polynomialFiltrationGradedEquiv`), and the residues at polynomials of larger
degree vanish on `L_{d+1}`. So a class with vanishing residues descends from `L_{d+1}` to `L_d`,
and hence lies in `L_0`; and the summand of a polynomial `π` of degree `d + 1` is hit, modulo
summands of smaller degree, by a lift to `L_{d+1}` of the section `h_π`.

The residue at infinity vanishes on the image of `K_{n+1}ᴹ(F)`, so exactness makes it factor
through the residues at the finite places; this is how the transfers of finite simple extensions
of `F` are defined.

## Main definitions

* `TauCeti.MilnorK.ratFuncTotalResidue F n`: the residue map
  `K_{n+1}ᴹ(F(t)) → ⊕_π K_nᴹ(F[t]/(π))`.
* `TauCeti.MilnorK.bassTateEquiv F n`: the splitting
  `K_{n+1}ᴹ(F(t)) ≃ K_{n+1}ᴹ(F) × ⊕_π K_nᴹ(F[t]/(π))`, `x ↦ (λ x, ∂ x)`.

## Main results

* `TauCeti.MilnorK.finite_setOf_ratFuncResidue_ne_zero`: every class of `K_*ᴹ(F(t))` has nonzero
  residue at only finitely many monic irreducible polynomials.
* `TauCeti.MilnorK.degreeMap_ratFunc_C_injective`,
  `TauCeti.MilnorK.exact_degreeMap_ratFunc_C_ratFuncTotalResidue` and
  `TauCeti.MilnorK.ratFuncTotalResidue_surjective`: **the Bass–Tate sequence is exact**.
* `TauCeti.MilnorK.bassTateEquiv_apply_snd`, `TauCeti.MilnorK.coe_bassTateEquiv_apply_fst` and
  `TauCeti.MilnorK.bassTateEquiv_degreeMap_ratFunc_C`: the splitting is given by `λ` and `∂`, and
  sends the image of `K_{n+1}ᴹ(F)` to the first factor.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Theorem III.7.4 and its proof, and Application III.6.5.2.
* J. Milnor, *Algebraic K-theory and quadratic forms*, Invent. Math. 9 (1970), 318–344,
  Theorem 2.3, which Milnor attributes to Tate.
-/

public section

noncomputable section

open Polynomial
open scoped DirectSum

namespace TauCeti.MilnorK

variable {F : Type*} [Field F]

/-- **Finite support of the residues at the finite places of `F(t)`.** Every class of `K_*ᴹ(F(t))`
has nonzero residue `∂_π` at only finitely many monic irreducible polynomials `π`. -/
theorem finite_setOf_ratFuncResidue_ne_zero (x : MilnorK (RatFunc F)) :
    {π : {π : F[X] // π.Monic ∧ Irreducible π} | ratFuncResidue F π.property.2 x ≠ 0}.Finite := by
  induction x using induction_on_symbol with
  | symbol l =>
    refine (l.finite_toSet.biUnion fun f _ ↦
      Place.finite_setOf_ord_adicOfIrreducible_ne_zero (f : RatFunc F)).subset fun π hπ ↦ ?_
    by_contra h
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at h
    exact hπ (ratFuncResidue_symbol_of_forall_ord_eq_zero _ h)
  | zero => simp
  | add x y hx hy =>
    refine (hx.union hy).subset fun π hπ ↦ ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h hπ
    exact hπ (by rw [map_add, h.1, h.2, add_zero])
  | zsmul m x hx =>
    refine hx.subset fun π hπ h ↦ hπ ?_
    rw [map_zsmul, h, smul_zero]

variable (F) in
/-- **The residue map of the Bass–Tate sequence**
`∂ : K_{n+1}ᴹ(F(t)) → ⊕_π K_nᴹ(F[t]/(π))`, the sum over the monic irreducible polynomials `π`, whose
`π`-coordinate is the residue `∂_π` (`TauCeti.MilnorK.coe_ratFuncTotalResidue_apply`). It is well
defined by `TauCeti.MilnorK.finite_setOf_ratFuncResidue_ne_zero`. The place at infinity is not
among the summands. -/
def ratFuncTotalResidue (n : ℕ) :
    degree (RatFunc F) (n + 1) →ₗ[ℤ]
      ⨁ π : {π : F[X] // π.Monic ∧ Irreducible π}, degree (F[X] ⧸ Ideal.span {(π : F[X])}) n where
  toFun x := DFinsupp.ofSupportFinite
    (fun π ↦ ⟨ratFuncResidue F π.property.2 x, ratFuncResidue_mem_degree _ x.property⟩)
    ((finite_setOf_ratFuncResidue_ne_zero (x : MilnorK (RatFunc F))).subset fun π hπ h ↦
      hπ (by simp [h]))
  map_add' x y := by
    ext π
    simp
  map_smul' c x := by
    ext π
    simp [DFinsupp.ofSupportFinite_apply, DirectSum.smul_apply, -zsmul_eq_mul]

/-- The `π`-coordinate of the residue map of the Bass–Tate sequence is the residue `∂_π`. -/
@[simp]
theorem coe_ratFuncTotalResidue_apply {n : ℕ} (x : degree (RatFunc F) (n + 1))
    (π : {π : F[X] // π.Monic ∧ Irreducible π}) :
    (ratFuncTotalResidue F n x π : MilnorK (F[X] ⧸ Ideal.span {(π : F[X])})) =
      ratFuncResidue F π.property.2 x := by
  simp [ratFuncTotalResidue, DFinsupp.ofSupportFinite_apply]

/-- **`K_nᴹ(F)` embeds in `K_nᴹ(F(t))`**, the first map of the Bass–Tate sequence being
injective. -/
theorem degreeMap_ratFunc_C_injective (n : ℕ) :
    Function.Injective (degreeMap (RatFunc.C : F →+* RatFunc F) n) := fun x y h ↦
  Subtype.ext (map_ratFunc_C_injective (by simpa using congrArg Subtype.val h))

/-- A class of `L_{d+1}` whose residues at the monic irreducible polynomials of degree `d + 1`
vanish lies in `L_d`: its image in the graded piece `L_{d+1} / L_d` has vanishing coordinates
under the inverse of `TauCeti.MilnorK.polynomialFiltrationGradedEquiv`. -/
private theorem mem_polynomialFiltration_of_ratFuncResidue_eq_zero {n d : ℕ}
    {x : MilnorK (RatFunc F)} (hx : x ∈ polynomialFiltration F (n + 1) (d + 1))
    (h : ∀ π : {π : F[X] // π.Monic ∧ Irreducible π ∧ π.natDegree = d + 1},
      ratFuncResidue F π.property.2.1 x = 0) :
    x ∈ polynomialFiltration F (n + 1) d := by
  have hy : (polynomialFiltrationGradedEquiv F n d).symm (Submodule.Quotient.mk ⟨x, hx⟩) = 0 := by
    ext π
    simpa using h π
  rwa [LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero, Submodule.mem_submoduleOf] at hy

/-- **Exactness of the Bass–Tate sequence in the middle**: a class of `K_{n+1}ᴹ(F(t))` has
vanishing residues at all the monic irreducible polynomials exactly when it comes from
`K_{n+1}ᴹ(F)`. -/
theorem exact_degreeMap_ratFunc_C_ratFuncTotalResidue (n : ℕ) :
    Function.Exact (degreeMap (RatFunc.C : F →+* RatFunc F) (n + 1)) (ratFuncTotalResidue F n) := by
  have hzero : polynomialFiltration F (n + 1) 0 =
      (degree F (n + 1)).map (map (RatFunc.C : F →+* RatFunc F)).toIntAlgHom.toLinearMap := by
    rw [polynomialFiltration_zero, RatFunc.algebraMap_eq_C]
  intro x
  constructor
  · intro hx
    have hmem : (x : MilnorK (RatFunc F)) ∈ ⨆ d, polynomialFiltration F (n + 1) d := by
      rw [iSup_polynomialFiltration]
      exact x.property
    obtain ⟨d, hd⟩ :=
      (Submodule.mem_iSup_of_directed _ (polynomialFiltration_mono _).directed_le).1 hmem
    -- Descend along the filtration to `L_0`, the image of `K_{n+1}ᴹ(F)`.
    have h0 : (x : MilnorK (RatFunc F)) ∈ polynomialFiltration F (n + 1) 0 := by
      induction d with
      | zero => exact hd
      | succ d ih =>
        refine ih (mem_polynomialFiltration_of_ratFuncResidue_eq_zero hd fun π ↦ ?_)
        simpa using congrArg (fun w ↦ (w ⟨π.val, π.property.1, π.property.2.1⟩ :
          MilnorK (F[X] ⧸ Ideal.span {(π : F[X])}))) hx
    rw [hzero] at h0
    obtain ⟨y, hy, hyx⟩ := h0
    exact ⟨⟨y, hy⟩, Subtype.ext (by simpa using hyx)⟩
  · rintro ⟨y, rfl⟩
    ext π
    rw [coe_ratFuncTotalResidue_apply, coe_degreeMap, DirectSum.zero_apply, ZeroMemClass.coe_zero]
    exact ratFuncResidue_eq_zero_of_mem_polynomialFiltration π.property.2
      π.property.2.natDegree_pos (by rw [hzero]; exact ⟨y, y.property, rfl⟩)

/-- The summand of a monic irreducible polynomial `π` of degree `d + 1` is hit modulo summands of
smaller degree: a lift `x ∈ L_{d+1}` of `h_π y` has residue `y` at `π`, and residue `0` at every
other monic irreducible polynomial of degree greater than `d`. -/
private theorem exists_ratFuncTotalResidue_eq {n d : ℕ}
    (π : {π : F[X] // π.Monic ∧ Irreducible π}) (hd : π.val.natDegree = d + 1)
    (y : degree (F[X] ⧸ Ideal.span {(π : F[X])}) n) :
    ∃ x, ratFuncTotalResidue F n x π = y ∧ ∀ π' : {π : F[X] // π.Monic ∧ Irreducible π},
      π' ≠ π → d < π'.val.natDegree → ratFuncTotalResidue F n x π' = 0 := by
  obtain ⟨⟨z, hz⟩, hzy⟩ :=
    Submodule.Quotient.mk_surjective _ (polynomialFiltrationSection F π.property.1 hd n y)
  have h1 (π' : {π : F[X] // π.Monic ∧ Irreducible π}) (hπ' : d < π'.val.natDegree) :
      ratFuncResidue F π'.property.2 z = polynomialFiltrationResidue F π'.property.2 hπ' n
        (polynomialFiltrationSection F π.property.1 hd n y) := by
    rw [← hzy, coe_polynomialFiltrationResidue_mk]
  refine ⟨⟨z, polynomialFiltration_le_degree _ _ hz⟩, Subtype.ext ?_, fun π' hne hπ' ↦
    Subtype.ext ?_⟩
  · rw [coe_ratFuncTotalResidue_apply, h1 π (by omega), ← LinearMap.comp_apply,
      polynomialFiltrationResidue_comp_polynomialFiltrationSection, LinearMap.id_apply]
  · rw [coe_ratFuncTotalResidue_apply, h1 π' hπ', ← LinearMap.comp_apply,
      polynomialFiltrationResidue_comp_polynomialFiltrationSection_of_ne π.property.1 hd
        π'.property.1 π'.property.2 hπ' (fun h ↦ hne (Subtype.ext h).symm),
      LinearMap.zero_apply, ZeroMemClass.coe_zero]

/-- **Surjectivity of the residue map of the Bass–Tate sequence**: every finite family of classes
`y_π ∈ K_nᴹ(F[t]/(π))` is the family of residues of a class of `K_{n+1}ᴹ(F(t))`. -/
theorem ratFuncTotalResidue_surjective (n : ℕ) :
    Function.Surjective (ratFuncTotalResidue F n) := by
  classical
  rw [← LinearMap.range_eq_top, eq_top_iff]
  -- By induction on `m`, the summands of the polynomials of degree at most `m` lie in the range.
  have key (m : ℕ) (π : {π : F[X] // π.Monic ∧ Irreducible π}) (hπ : π.val.natDegree ≤ m)
      (y : degree (F[X] ⧸ Ideal.span {(π : F[X])}) n) :
      DirectSum.of (fun π : {π : F[X] // π.Monic ∧ Irreducible π} ↦
        degree (F[X] ⧸ Ideal.span {(π : F[X])}) n) π y ∈
          LinearMap.range (ratFuncTotalResidue F n) := by
    induction m generalizing π with
    | zero => exact absurd hπ (Nat.pos_iff_ne_zero.1 π.property.2.natDegree_pos ∘ Nat.le_zero.1)
    | succ m ih =>
      rcases hπ.lt_or_eq with hlt | hdeg
      · exact ih π (Nat.lt_succ_iff.1 hlt) y
      obtain ⟨x, hxπ, hx⟩ := exists_ratFuncTotalResidue_eq π hdeg y
      -- The difference `∂ x - y` is supported on polynomials of degree at most `m`.
      set e := DirectSum.of (fun π : {π : F[X] // π.Monic ∧ Irreducible π} ↦
        degree (F[X] ⧸ Ideal.span {(π : F[X])}) n) π y - ratFuncTotalResidue F n x
      have he (π' : {π : F[X] // π.Monic ∧ Irreducible π}) (hπ' : m < π'.val.natDegree) :
          e π' = 0 := by
        rw [DirectSum.sub_apply]
        by_cases h : π' = π
        · subst h
          rw [hxπ, DirectSum.of_eq_same, sub_self]
        · rw [hx π' h hπ', DirectSum.of_eq_of_ne _ _ _ h, sub_self]
      have hdiff : e ∈ LinearMap.range (ratFuncTotalResidue F n) := by
        rw [← DirectSum.sum_support_of e]
        exact Submodule.sum_mem _ fun π' hπ' ↦
          ih π' (not_lt.1 fun hlt ↦ (DFinsupp.mem_support_iff.1 hπ') (he π' hlt)) _
      rw [← add_sub_cancel (ratFuncTotalResidue F n x) (DirectSum.of _ π y)]
      exact add_mem (LinearMap.mem_range_self _ x) hdiff
  rintro w -
  induction w using DirectSum.induction_on with
  | zero => exact zero_mem _
  | of π y => exact key _ π le_rfl y
  | add w w' hw hw' => exact add_mem hw hw'

variable (F) in
/-- The leading-coefficient specialization `λ : K_{n+1}ᴹ(F(t)) → K_{n+1}ᴹ(F)` in degree
`n + 1`. -/
private def degreeLeadingCoeffSpecialization (n : ℕ) :
    degree (RatFunc F) n →ₗ[ℤ] degree F n :=
  (leadingCoeffSpecialization F).toIntAlgHom.toLinearMap.restrict fun _ hx ↦
    leadingCoeffSpecialization_mem_degree hx

private theorem coe_degreeLeadingCoeffSpecialization_apply {n : ℕ} (x : degree (RatFunc F) n) :
    (degreeLeadingCoeffSpecialization F n x : MilnorK F) = leadingCoeffSpecialization F x :=
  LinearMap.coe_restrict_apply _ x

private theorem bassTate_bijective (n : ℕ) :
    Function.Bijective ((degreeLeadingCoeffSpecialization F (n + 1)).prod
      (ratFuncTotalResidue F n)) := by
  have hlc (y : degree F (n + 1)) :
      degreeLeadingCoeffSpecialization F (n + 1) (degreeMap RatFunc.C (n + 1) y) = y :=
    Subtype.ext (by simp [coe_degreeLeadingCoeffSpecialization_apply])
  have hexact := exact_degreeMap_ratFunc_C_ratFuncTotalResidue (F := F) n
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun ⟨y, w⟩ ↦ ?_⟩
  · rw [LinearMap.prod_apply, Function.prod_apply, Prod.mk_eq_zero] at hx
    obtain ⟨y, rfl⟩ := (hexact x).1 hx.2
    rw [hlc] at hx
    rw [hx.1, map_zero]
  · obtain ⟨x, rfl⟩ := ratFuncTotalResidue_surjective n w
    refine ⟨x + degreeMap RatFunc.C (n + 1) (y - degreeLeadingCoeffSpecialization F (n + 1) x), ?_⟩
    rw [LinearMap.prod_apply, Function.prod_apply, map_add, map_add, hlc, add_sub_cancel,
      (hexact _).2 ⟨_, rfl⟩, add_zero]

variable (F) in
/-- **The Bass–Tate sequence is split exact** (Weibel, Theorem III.7.4): the leading-coefficient
specialization `λ` and the residue map `∂` decompose
`K_{n+1}ᴹ(F(t)) ≃ K_{n+1}ᴹ(F) × ⊕_π K_nᴹ(F[t]/(π))`, `x ↦ (λ x, ∂ x)`, the sum running over the
monic irreducible polynomials `π`. The image of `K_{n+1}ᴹ(F)` is the first factor
(`TauCeti.MilnorK.bassTateEquiv_degreeMap_ratFunc_C`). -/
def bassTateEquiv (n : ℕ) :
    degree (RatFunc F) (n + 1) ≃ₗ[ℤ] degree F (n + 1) ×
      ⨁ π : {π : F[X] // π.Monic ∧ Irreducible π}, degree (F[X] ⧸ Ideal.span {(π : F[X])}) n :=
  LinearEquiv.ofBijective _ (bassTate_bijective n)

/-- The first coordinate of `TauCeti.MilnorK.bassTateEquiv` is the leading-coefficient
specialization `λ`. -/
@[simp]
theorem coe_bassTateEquiv_apply_fst {n : ℕ} (x : degree (RatFunc F) (n + 1)) :
    ((bassTateEquiv F n x).1 : MilnorK F) = leadingCoeffSpecialization F x := by
  rw [bassTateEquiv, LinearEquiv.ofBijective_apply, LinearMap.prod_apply, Function.prod_apply,
    coe_degreeLeadingCoeffSpecialization_apply]

/-- The second coordinate of `TauCeti.MilnorK.bassTateEquiv` is the residue map `∂`. -/
@[simp]
theorem bassTateEquiv_apply_snd {n : ℕ} (x : degree (RatFunc F) (n + 1)) :
    (bassTateEquiv F n x).2 = ratFuncTotalResidue F n x := by
  rw [bassTateEquiv, LinearEquiv.ofBijective_apply, LinearMap.prod_apply, Function.prod_apply]

/-- `TauCeti.MilnorK.bassTateEquiv` sends the image of `y ∈ K_{n+1}ᴹ(F)` to `(y, 0)`. -/
@[simp]
theorem bassTateEquiv_degreeMap_ratFunc_C {n : ℕ} (y : degree F (n + 1)) :
    bassTateEquiv F n (degreeMap RatFunc.C (n + 1) y) = (y, 0) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · simp
  · rw [bassTateEquiv_apply_snd]
    exact (exact_degreeMap_ratFunc_C_ratFuncTotalResidue n _).2 ⟨y, rfl⟩

end TauCeti.MilnorK
