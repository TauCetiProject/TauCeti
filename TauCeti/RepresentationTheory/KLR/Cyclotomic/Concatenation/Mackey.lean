/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Concatenation.LastStrand
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Concatenation.Grading
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions
public import TauCeti.RingTheory.Idempotents.Corner.Basic

/-!
# The cyclotomic last-crossing map

The last crossing defines a balanced map from the two copies of the cyclotomic algebra on
`n + 1` strands, tensored over the initial `n` strands, to the last-colour corner on
`n + 2` strands. Its image for distinct colours is the entire corner. Cutting the left
tensor factor on the right and the right tensor factor on the left gives the summand
that represents induction after restriction. The map respects both outer actions and adds
the degree of the coloured crossing on homogeneous pure tensors.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, proof of Theorem 5.1.
-/

public section

noncomputable section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open MulOpposite
open QuiverHeckeAlgebra (lastColorIdempotent lastColorIdempotent_def psi)

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {Λ : I → ℕ} {n : ℕ}

local notation "small" => CyclotomicQuiverHeckeAlgebra P n Λ
local notation "middle" => CyclotomicQuiverHeckeAlgebra P (n + 1) Λ
local notation "large" => CyclotomicQuiverHeckeAlgebra P (n + 2) Λ
local notation "inc" => initialBlockMap P Λ n (n + 1) (by omega)
local notation "place" => initialBlockMap P Λ (n + 1) (n + 2) (by omega)
local notation "p" => fun c ↦ (mkAlgHom (lastColorIdempotent P n c) : middle)
local notation "q" => fun c ↦ (mkAlgHom (lastColorIdempotent P (n + 1) c) : large)
local notation "cross" => (mkAlgHom (psi (P := P) (Fin.last n)) : large)

/-- The initial block acts on the right by multiplication by its image. -/
local instance initialBlockRightAction : Module smallᵐᵒᵖ middle :=
  initialBlockModule P Λ n (n + 1) (by omega)

/-- The initial block acts on the left by multiplication by its image. -/
local instance initialBlockLeftAction : Module small middle :=
  Module.compHom middle (inc).toRingHom

private theorem initialBlockLeft_smul (a : small) (x : middle) : a • x = inc a * x := (rfl)

local instance : SMulCommClass middle smallᵐᵒᵖ middle where
  smul_comm a b x := by
    simp only [initialBlockModule_smul, smul_eq_mul, mul_assoc]

local instance : SMulCommClass small middleᵐᵒᵖ middle where
  smul_comm a b x := by
    simp only [initialBlockLeft_smul, MulOpposite.smul_eq_mul_unop, mul_assoc]

variable (P Λ n) in
/-- The tensor of two copies of the cyclotomic algebra on `n + 1` strands over the
algebra on the first `n` strands, acting by right and left multiplication respectively. -/
abbrev initialBlockTensor := BalancedTensorProduct k small middle middle

/-- The outer left action on the tensor acts by multiplication in the first factor. -/
instance initialBlockTensorLeftModule : Module middle (initialBlockTensor P Λ n) :=
  BalancedTensorProduct.leftModule middle

/-- The outer right action on the tensor acts by multiplication in the second factor. -/
instance initialBlockTensorRightModule : Module middleᵐᵒᵖ (initialBlockTensor P Λ n) :=
  BalancedTensorProduct.rightModule middleᵐᵒᵖ

variable (P Λ n) in
/-- The pure tensor of two elements over the initial cyclotomic block. -/
def initialBlockTensorTmul (a b : middle) : initialBlockTensor P Λ n :=
  BalancedTensorProduct.tmul k small a b

/-- An initial-block coefficient can be moved from one tensor factor to the other. -/
theorem initialBlockTensorTmul_balance (c : small) (a b : middle) :
    initialBlockTensorTmul P Λ n (a * inc c) b =
      initialBlockTensorTmul P Λ n a (inc c * b) := by
  simpa only [initialBlockTensorTmul, initialBlockModule_smul, unop_op, initialBlockLeft_smul] using
    BalancedTensorProduct.balance k small c a b

/-- Left multiplication on the tensor acts on the first coefficient. -/
@[simp]
theorem smul_initialBlockTensorTmul (c a b : middle) :
    c • initialBlockTensorTmul P Λ n a b = initialBlockTensorTmul P Λ n (c * a) b := by
  exact BalancedTensorProduct.smul_tmul_left middle c a b

/-- Right multiplication on the tensor acts on the second coefficient. -/
@[simp]
theorem op_smul_initialBlockTensorTmul (c a b : middle) :
    op c • initialBlockTensorTmul P Λ n a b = initialBlockTensorTmul P Λ n a (b * c) := by
  exact BalancedTensorProduct.smul_tmul_right middleᵐᵒᵖ (op c) a b

private theorem commute_initialBlockMap_lastColor (c : I) (a : small) :
    Commute (inc a) (p c) := by
  simp only [lastColorIdempotent_def]
  exact commute_initialBlockMap_mkAlgHom_blockMap _ _ le_rfl a _

private theorem place_p_eq_diagonal (c : I) :
    place (p c) = mkAlgHom (QuiverHeckeAlgebra.diagonal (P := P)
      (fun t : Fin (n + 2) → I ↦ if t (Fin.last n).castSucc = c then 1 else 0)) := by
  simp only [initialBlockMap_mkAlgHom, lastColorIdempotent_def,
    QuiverHeckeAlgebra.blockMap_blockMap, zero_add]
  exact congrArg mkAlgHom
    (QuiverHeckeAlgebra.blockMap_e_const_eq_diagonal (Fin.last n).castSucc c)

private theorem lastColorIdempotent_mul_lastCrossing (c : I) :
    q c * cross = cross * place (p c) := by
  dsimp only
  rw [place_p_eq_diagonal, QuiverHeckeAlgebra.lastColorIdempotent_eq_diagonal, ← map_mul,
    ← map_mul, QuiverHeckeAlgebra.diagonal_mul_psi]
  congr 3
  funext t
  simp [Fin.last, Fin.castSucc]

private theorem place_lastColorIdempotent_mul_lastCrossing (c : I) :
    place (p c) * cross = cross * q c := by
  dsimp only
  rw [place_p_eq_diagonal, QuiverHeckeAlgebra.lastColorIdempotent_eq_diagonal, ← map_mul,
    ← map_mul, QuiverHeckeAlgebra.diagonal_mul_psi]
  congr 3
  funext t
  simp [Fin.last, Fin.castSucc]

private theorem commute_place_inc_cross (a : small) : Commute (place (inc a)) cross := by
  rw [initialBlockMap_initialBlockMap]
  have h := commute_initialBlockMap_mkAlgHom_blockMap (P := P) (Λ := Λ)
    (n := n) (b := n) (n' := 2) (m := n + 2) (by omega) le_rfl le_rfl a (psi 0)
  simpa only [QuiverHeckeAlgebra.blockMap_psi, Fin.val_zero, add_zero, Fin.last] using h

private theorem commute_place_inc_cut_cross (i j : I) (a : small) :
    Commute (place (inc a)) (q i * cross * q j) :=
  ((commute_initialBlockMap_lastColor (n := n + 1) i _).mul_right
    (commute_place_inc_cross a)).mul_right (commute_initialBlockMap_lastColor (n := n + 1) j _)

variable (P Λ n) in
/-- Multiply through the last crossing, cutting its left colour to `i` and its right colour to
`j`. The map balances over the first `n` strands because their image commutes with the crossing. -/
def lastCrossingMap (i j : I) : initialBlockTensor P Λ n →ₗ[k] large := by
  let f : middle →ₗ[k] large := (place).toLinearMap
  let c : large := q i * cross * q j
  refine BalancedTensorProduct.lift
    ((LinearMap.mul k large).compl₁₂ (LinearMap.mulRight k c ∘ₗ f) f) ?_
  intro a x y
  simp only [LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearMap.mul_apply',
    LinearMap.mulRight_apply, initialBlockModule_smul, unop_op, initialBlockLeft_smul]
  have hc : Commute (place (inc a)) c := commute_place_inc_cut_cross i j a
  simp only [f, AlgHom.toLinearMap_apply, map_mul, mul_assoc, hc.left_comm]

/-- On pure tensors the last-crossing map places both coefficients on the initial strands. -/
@[simp]
theorem lastCrossingMap_tmul (i j : I) (a b : middle) :
    lastCrossingMap P Λ n i j (initialBlockTensorTmul P Λ n a b) =
      place a * (q i * cross * q j) * place b := by
  simp only [lastCrossingMap, initialBlockTensorTmul, BalancedTensorProduct.lift_tmul,
    LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearMap.mul_apply',
    LinearMap.mulRight_apply, AlgHom.toLinearMap_apply]

/-- The last-crossing map intertwines the outer left actions. -/
theorem lastCrossingMap_smul (i j : I) (c : middle) (x : initialBlockTensor P Λ n) :
    lastCrossingMap P Λ n i j (c • x) = place c * lastCrossingMap P Λ n i j x := by
  induction x using BalancedTensorProduct.induction_on with
  | ht a b =>
    simpa only [initialBlockTensorTmul] using (show
        lastCrossingMap P Λ n i j (c • initialBlockTensorTmul P Λ n a b) =
          place c * lastCrossingMap P Λ n i j (initialBlockTensorTmul P Λ n a b) by
      simp only [smul_initialBlockTensorTmul, lastCrossingMap_tmul, map_mul, mul_assoc])
  | ha x y hx hy => simp only [smul_add, map_add, hx, hy, mul_add]

/-- The last-crossing map intertwines the outer right actions. -/
theorem lastCrossingMap_op_smul (i j : I) (c : middle) (x : initialBlockTensor P Λ n) :
    lastCrossingMap P Λ n i j (op c • x) = lastCrossingMap P Λ n i j x * place c := by
  induction x using BalancedTensorProduct.induction_on with
  | ht a b =>
    simpa only [initialBlockTensorTmul] using (show
        lastCrossingMap P Λ n i j (op c • initialBlockTensorTmul P Λ n a b) =
          lastCrossingMap P Λ n i j (initialBlockTensorTmul P Λ n a b) * place c by
      simp only [op_smul_initialBlockTensorTmul, lastCrossingMap_tmul, map_mul, mul_assoc])
  | ha x y hx hy => simp only [smul_add, map_add, hx, hy, add_mul]

private theorem lastCrossingMap_tmul_mem_corner (i j : I) (a b : middle) :
    lastCrossingMap P Λ n i j (initialBlockTensorTmul P Λ n a b) ∈
      cornerSubmodule k (q i) (q j) := by
  rw [lastCrossingMap_tmul, cornerSubmodule_def]
  refine ⟨place a * cross * place b, ?_⟩
  simp only [LinearMap.mulLeftRight_apply, mul_assoc]
  rw [← (commute_initialBlockMap_lastColor (n := n + 1) i a).left_comm,
    (commute_initialBlockMap_lastColor (n := n + 1) j b).eq]

variable (P Λ n) in
/-- Cut a balanced tensor on the right of its first factor by the last colour `j`,
and on the left of its second factor by the last colour `i`. The image identifies the
tensor of the two corresponding one-sided ideals over the initial strands. -/
def lastColorTensorProjection (i j : I) : initialBlockTensor P Λ n →ₗ[k] initialBlockTensor P Λ n :=
  BalancedTensorProduct.map (LinearMap.mulRight k (p j)) (LinearMap.mulLeft k (p i))
    (fun a x ↦ by
      simp only [LinearMap.mulRight_apply, initialBlockModule_smul, unop_op,
        (commute_initialBlockMap_lastColor j a).right_comm])
    (fun a y ↦ by
      simpa only [LinearMap.mulLeft_apply, initialBlockLeft_smul] using
        (commute_initialBlockMap_lastColor i a).symm.left_comm y)

/-- The projection acts by the two last-colour cuts on pure tensors. -/
@[simp]
theorem lastColorTensorProjection_tmul (i j : I) (a b : middle) :
    lastColorTensorProjection P Λ n i j (initialBlockTensorTmul P Λ n a b) =
      initialBlockTensorTmul P Λ n (a * p j) (p i * b) := by
  simp only [lastColorTensorProjection, initialBlockTensorTmul, BalancedTensorProduct.map_tmul,
    LinearMap.mulRight_apply, LinearMap.mulLeft_apply]

/-- The projection commutes with the outer left action. -/
theorem lastColorTensorProjection_smul (i j : I) (c : middle) (x : initialBlockTensor P Λ n) :
    lastColorTensorProjection P Λ n i j (c • x) = c • lastColorTensorProjection P Λ n i j x := by
  induction x using BalancedTensorProduct.induction_on with
  | ht a b =>
    simpa only [initialBlockTensorTmul] using (show
        lastColorTensorProjection P Λ n i j (c • initialBlockTensorTmul P Λ n a b) =
          c • lastColorTensorProjection P Λ n i j (initialBlockTensorTmul P Λ n a b) by
      simp only [smul_initialBlockTensorTmul, lastColorTensorProjection_tmul, mul_assoc])
  | ha x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- The projection commutes with the outer right action. -/
theorem lastColorTensorProjection_op_smul (i j : I) (c : middle) (x : initialBlockTensor P Λ n) :
    lastColorTensorProjection P Λ n i j (op c • x) =
      op c • lastColorTensorProjection P Λ n i j x := by
  induction x using BalancedTensorProduct.induction_on with
  | ht a b =>
    simpa only [initialBlockTensorTmul] using (show
        lastColorTensorProjection P Λ n i j (op c • initialBlockTensorTmul P Λ n a b) =
          op c • lastColorTensorProjection P Λ n i j (initialBlockTensorTmul P Λ n a b) by
      simp only [op_smul_initialBlockTensorTmul, lastColorTensorProjection_tmul, mul_assoc])
  | ha x y hx hy => simp only [smul_add, map_add, hx, hy]

private theorem isIdempotentElem_mkAlgHom_lastColor (c : I) : IsIdempotentElem (p c) :=
  (QuiverHeckeAlgebra.isIdempotentElem_lastColorIdempotent P n c).map mkAlgHom

/-- The two last-colour cuts are a projection. -/
theorem isIdempotentElem_lastColorTensorProjection (i j : I) :
    IsIdempotentElem (lastColorTensorProjection P Λ n i j) := by
  apply BalancedTensorProduct.hom_ext
  intro a b
  -- Endomorphism multiplication is composition, and the tensor notation uses the same actions.
  change lastColorTensorProjection P Λ n i j
      (lastColorTensorProjection P Λ n i j (initialBlockTensorTmul P Λ n a b)) =
    lastColorTensorProjection P Λ n i j (initialBlockTensorTmul P Λ n a b)
  simp only [lastColorTensorProjection_tmul, mul_assoc a, ← mul_assoc (p i),
    (isIdempotentElem_mkAlgHom_lastColor i).eq, (isIdempotentElem_mkAlgHom_lastColor j).eq]

/-- The last-crossing map factors through the two last-colour cuts on the source tensor.
This expresses that the crossing exchanges the two strand colours. -/
theorem lastCrossingMap_comp_lastColorTensorProjection (i j : I) :
    lastCrossingMap P Λ n i j ∘ₗ lastColorTensorProjection P Λ n i j =
      lastCrossingMap P Λ n i j := by
  apply BalancedTensorProduct.hom_ext
  intro a b
  -- Use the pure tensor constructor for the same restricted actions.
  change (lastCrossingMap P Λ n i j ∘ₗ lastColorTensorProjection P Λ n i j)
      (initialBlockTensorTmul P Λ n a b) =
    lastCrossingMap P Λ n i j (initialBlockTensorTmul P Λ n a b)
  simp only [LinearMap.comp_apply, lastColorTensorProjection_tmul, lastCrossingMap_tmul, map_mul]
  have hleft : place (p j) * (q i * cross * q j) = q i * cross * q j := by
    rw [mul_assoc (q i), (commute_initialBlockMap_lastColor (n := n + 1) i (p j)).left_comm,
      ← mul_assoc (place (p j)), place_lastColorIdempotent_mul_lastCrossing,
      mul_assoc cross, (isIdempotentElem_mkAlgHom_lastColor (n := n + 1) j).eq,
      ← mul_assoc]
  have hright : (q i * cross * q j) * place (p i) = q i * cross * q j := by
    rw [(commute_initialBlockMap_lastColor (n := n + 1) j (p i)).symm.right_comm,
      mul_assoc (q i) cross, ← lastColorIdempotent_mul_lastCrossing,
      ← mul_assoc (q i), (isIdempotentElem_mkAlgHom_lastColor (n := n + 1) i).eq]
  calc
    _ = place a * ((place (p j) * (q i * cross * q j)) * place (p i)) * place b := by
      simp only [mul_assoc]
    _ = _ := by rw [hleft, hright]

/-- The last-crossing map takes values in the last-colour corner for any pair of colours. -/
theorem lastCrossingMap_mem_corner (i j : I) (x : initialBlockTensor P Λ n) :
    lastCrossingMap P Λ n i j x ∈ cornerSubmodule k (q i) (q j) := by
  induction x using BalancedTensorProduct.induction_on with
  | ht a b => exact lastCrossingMap_tmul_mem_corner i j a b
  | ha x y hx hy => simpa only [map_add] using add_mem hx hy

/-- For distinct last colours the last-crossing map surjects onto the corresponding corner. -/
theorem range_lastCrossingMap {i j : I} (hij : i ≠ j) :
    LinearMap.range (lastCrossingMap P Λ n i j) = cornerSubmodule k (q i) (q j) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact lastCrossingMap_mem_corner i j x
  · rw [cornerSubmodule_def]
    rintro _ ⟨x, hx⟩
    rw [← hx, LinearMap.mulLeftRight_apply]
    refine Submodule.span_le.mpr ?_
      (mkAlgHom_lastColorIdempotent_mul_mul_lastColorIdempotent_mem_span i j hij x)
    rintro _ ⟨a, b, rfl⟩
    exact ⟨initialBlockTensorTmul P Λ n a b, lastCrossingMap_tmul i j a b⟩

variable (P Λ n) in
/-- The last-crossing comparison from the summand cut by the two intermediate last colours
to the corner cut by the two final last colours. -/
def lastColorCornerComparison (i j : I) :
    LinearMap.range (lastColorTensorProjection P Λ n i j) →ₗ[k] cornerSubmodule k (q i) (q j) :=
  ((lastCrossingMap P Λ n i j).codRestrict _ (lastCrossingMap_mem_corner i j)).domRestrict _

/-- On the cut summand the comparison has the same underlying value as the last-crossing map. -/
@[simp]
theorem coe_lastColorCornerComparison_apply (i j : I)
    (x : LinearMap.range (lastColorTensorProjection P Λ n i j)) :
    ↑(lastColorCornerComparison P Λ n i j x) = lastCrossingMap P Λ n i j x.val :=
  (rfl)

/-- For distinct colours the last-crossing comparison from the cut summand is surjective. -/
theorem surjective_lastColorCornerComparison {i j : I} (hij : i ≠ j) :
    Function.Surjective (lastColorCornerComparison P Λ n i j) := by
  intro z
  obtain ⟨x, hx⟩ := (range_lastCrossingMap hij).ge z.property
  let cut := lastColorTensorProjection P Λ n i j
  refine ⟨⟨cut x, LinearMap.mem_range_self cut x⟩, Subtype.ext ?_⟩
  rw [coe_lastColorCornerComparison_apply, ← LinearMap.comp_apply,
    lastCrossingMap_comp_lastColorTensorProjection, hx]

private theorem cutCross_mem_gradedPiece (i j : I) :
    q i * cross * q j ∈ gradedPiece P (n + 2) Λ (A.crossingDegree i j) := by
  rw [lastColorIdempotent_mul_lastCrossing, mul_assoc, place_p_eq_diagonal]
  dsimp only
  rw [QuiverHeckeAlgebra.lastColorIdempotent_eq_diagonal, ← map_mul, ← map_mul,
    QuiverHeckeAlgebra.diagonal_mul_diagonal]
  apply mkAlgHom_mem_gradedPiece
  rw [QuiverHeckeAlgebra.diagonal_def, Finset.mul_sum]
  apply sum_mem
  intro t _
  by_cases hi : t (Fin.last n).castSucc = i
  · by_cases hj : t (Fin.last (n + 1)) = j
    · have hi' : t ⟨(Fin.last n : ℕ), by omega⟩ = i := hi
      have hj' : t ⟨(Fin.last n : ℕ) + 1, by omega⟩ = j := hj
      simpa only [Pi.mul_apply, hi, hj, hi', hj', ite_true, mul_one, one_smul] using
        (QuiverHeckeAlgebra.psi_mul_e_mem_gradedPiece P (Fin.last n) t)
    · simp [hi, hj]
  · simp [hi]

/-- The last-crossing comparison adds the crossing degree to the sum of the degrees of its
two homogeneous coefficients. -/
theorem lastCrossingMap_tmul_mem_gradedPiece (i j : I) {a b : middle} {r s : ℤ}
    (ha : a ∈ gradedPiece P (n + 1) Λ r) (hb : b ∈ gradedPiece P (n + 1) Λ s) :
    lastCrossingMap P Λ n i j (initialBlockTensorTmul P Λ n a b) ∈
      gradedPiece P (n + 2) Λ (r + A.crossingDegree i j + s) := by
  rw [lastCrossingMap_tmul]
  exact SetLike.mul_mem_graded
    (SetLike.mul_mem_graded (initialBlockMap_mem_gradedPiece (by omega) ha)
      (cutCross_mem_gradedPiece i j))
    (initialBlockMap_mem_gradedPiece (by omega) hb)

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
