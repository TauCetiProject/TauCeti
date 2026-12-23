/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorAlgebra.Relative.Basic
public import TauCeti.RepresentationTheory.Quiver.Preprojective.ReverseArrowGrading
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.OfArrows
import TauCeti.RingTheory.TwoSidedIdeal.Operations

/-!
# The preprojective algebra as a relative tensor algebra

Count formal reverse arrows, giving the original path algebra degree zero.
The preprojective relation has degree one, so it imposes relations on the
generating bimodule but no further relations on its tensor powers.
Thus the preprojective algebra is the tensor algebra over the original path
algebra of its reverse-arrow degree-one piece. This presentation separates the
algebra construction from identifying the generating bimodule with an Ext group
in the hereditary case.

We use the universal properties of `RelativeTensorAlgebra` and
`PathAlgebra.liftAlgHomOfArrows`, as in the path algebra presentation in
`TauCeti.RepresentationTheory.Quiver.PathAlgebra.Relative.Tensor`.

## References

* C. M. Ringel, *The preprojective algebra of a quiver*, Theorem A.
* W. Crawley-Boevey, *Preprojective algebras, differential operators and a Conze
  embedding for deformations of Kleinian singularities*, Sections 2–3.
-/

public section

noncomputable section

namespace TauCeti

open _root_.Quiver PathAlgebra MulOpposite

universe u v w

variable (k : Type w) (Q : Type u) [CommRing k] [Quiver.{v} Q] [Fintype Q]
  [∀ i j : Q, Fintype (i ⟶ j)]

local notation "P" => pathAlgebra k Q
local notation "Π" => preprojectiveAlgebra k Q
local notation "π" => preprojectiveMk k Q
local notation "j₀" => pathAlgebraToPreprojective k Q
local notation "G" => preprojectiveReverseArrowGrade k Q

attribute [local instance] preprojectiveReverseArrowGradedAlgebra

/-- Original paths belong to reverse-arrow degree zero. -/
theorem pathAlgebraToPreprojective_mem_preprojectiveReverseArrowGrade_zero (s : P) :
    j₀ s ∈ G 0 := by
  rw [preprojectiveReverseArrowGrade_zero_eq_range]
  exact LinearMap.mem_range_self (j₀).toLinearMap s

/-- The left path-algebra action preserves each reverse-arrow degree. -/
instance (n : ℕ) : Module P (G n) :=
  letI : Module P Π := Module.compHom Π (j₀).toRingHom
  letI : SMul P (G n) := ⟨fun s x ↦ ⟨j₀ s * x.val, by
    simpa only [zero_add] using SetLike.mul_mem_graded
      (pathAlgebraToPreprojective_mem_preprojectiveReverseArrowGrade_zero k Q s) x.property⟩⟩
  Function.Injective.module _ (G n).subtype.toAddMonoidHom Subtype.coe_injective
    (fun _ _ ↦ rfl)

/-- The right path-algebra action preserves each reverse-arrow degree. -/
instance (n : ℕ) : Module Pᵐᵒᵖ (G n) :=
  letI : Module Pᵐᵒᵖ Π := Module.compHom Π (j₀).toRingHom.op
  letI : SMul Pᵐᵒᵖ (G n) := ⟨fun s x ↦ ⟨x.val * j₀ s.unop, by
    simpa only [add_zero] using SetLike.mul_mem_graded x.property
      (pathAlgebraToPreprojective_mem_preprojectiveReverseArrowGrade_zero k Q s.unop)⟩⟩
  Function.Injective.module _ (G n).subtype.toAddMonoidHom Subtype.coe_injective
    (fun _ _ ↦ rfl)

variable {k Q} in
/-- The left action multiplies by the image of the original path algebra. -/
@[simp] theorem coe_preprojectiveReverseArrowGrade_smul {n : ℕ} (s : P) (x : G n) :
    (↑(s • x) : Π) = j₀ s * x := (rfl)

variable {k Q} in
/-- The opposite action multiplies on the right. -/
@[simp] theorem coe_preprojectiveReverseArrowGrade_op_smul {n : ℕ} (s : Pᵐᵒᵖ) (x : G n) :
    (↑(s • x) : Π) = x.val * j₀ s.unop := (rfl)

instance (n : ℕ) : IsScalarTower k P (G n) where
  smul_assoc c s x := Subtype.ext (by simp)

instance (n : ℕ) : IsScalarTower k Pᵐᵒᵖ (G n) where
  smul_assoc c s x := Subtype.ext (by simp)

instance (n : ℕ) : SMulCommClass P Pᵐᵒᵖ (G n) where
  smul_comm s t x := Subtype.ext (by simp [mul_assoc])

local notation "V" => G 1
local notation "T" => RelativeTensorAlgebra k P V
local notation "b₀" => RelativeTensorAlgebra.base k P V
local notation "gen" => RelativeTensorAlgebra.ι k P V

namespace PreprojectiveTensor

private def evaluate : T →ₐ[k] Π :=
  RelativeTensorAlgebra.lift j₀ (V).subtype
    (by intro s x; simp) (by intro s x; simp)

private theorem evaluate_base (s : P) : evaluate k Q (b₀ s) = j₀ s := by
  erw [evaluate, RelativeTensorAlgebra.lift_base]

private theorem evaluate_gen (x : V) : evaluate k Q (gen x) = x.val := by
  erw [evaluate, RelativeTensorAlgebra.lift_ι_apply, Submodule.subtype_apply]

private def reverseGen {i j : Q} (a : i ⟶ j) : V :=
  ⟨π (ofArrow (Quiver.reverse (Symmetrify.of.map a))),
    preprojectiveMk_reverse_mem_preprojectiveReverseArrowGrade_one k Q a⟩

private def arrow {i j : Symmetrify Q} (a : i ⟶ j) : T :=
  Sum.elim (fun f ↦ b₀ (ofArrow f)) (fun f ↦ gen (reverseGen k Q f)) a

-- The vertices of Symmetrify Q are those of Q. The rewrites below use erw
-- where the two quiver structures have definitionally equal vertex types.
private theorem embed_vertex (i : Q) :
    j₀ (vertexIdempotent k i) = π (vertexIdempotent (Q := Symmetrify Q) k i) := by
  erw [vertexIdempotent_eq_ofPath, pathAlgebraToPreprojective_ofPath,
    Prefunctor.mapTotalPath_mk, Prefunctor.mapPath_nil, symmetrify_of_obj,
    vertexIdempotent_eq_ofPath]

private theorem target_arrow {i j : Symmetrify Q} (a : i ⟶ j) :
    b₀ (vertexIdempotent k j) * arrow k Q a = arrow k Q a := by
  rcases a with f | f
  · simp only [arrow, Sum.elim_inl, ← map_mul]
    erw [vertexIdempotent_mul_ofArrow_self]
  · simp only [arrow, Sum.elim_inr, ← RelativeTensorAlgebra.ι_smul]
    apply congrArg gen
    apply Subtype.ext
    erw [coe_preprojectiveReverseArrowGrade_smul, embed_vertex, reverseGen, ← map_mul,
      vertexIdempotent_mul_ofArrow_self]
    rfl

private theorem arrow_source {i j : Symmetrify Q} (a : i ⟶ j) :
    arrow k Q a * b₀ (vertexIdempotent k i) = arrow k Q a := by
  rcases a with f | f
  · simp only [arrow, Sum.elim_inl, ← map_mul]
    erw [ofArrow_mul_vertexIdempotent_self]
  · simp only [arrow, Sum.elim_inr, ← RelativeTensorAlgebra.ι_op_smul]
    apply congrArg gen
    apply Subtype.ext
    erw [coe_preprojectiveReverseArrowGrade_op_smul, unop_op, embed_vertex, reverseGen,
      ← map_mul, ofArrow_mul_vertexIdempotent_self]

private def encode : pathAlgebra k (Symmetrify Q) →ₐ[k] T :=
  liftAlgHomOfArrows k (fun i ↦ b₀ (vertexIdempotent k i))
    ((completeOrthogonalIdempotents_vertexIdempotent k Q).map (b₀).toRingHom)
    (arrow k Q) (target_arrow k Q) (arrow_source k Q)

private theorem encode_vertex (i : Symmetrify Q) :
    encode k Q (vertexIdempotent k i) = b₀ (vertexIdempotent k i) :=
  liftAlgHomOfArrows_vertexIdempotent k _ _ _ (target_arrow k Q) (arrow_source k Q) i

private theorem encode_arrow {i j : Symmetrify Q} (a : i ⟶ j) :
    encode k Q (ofArrow a) = arrow k Q a := by
  rw [ofArrow_eq_ofPath]
  exact liftAlgHomOfArrows_ofPath_toPath k _ _ _ (target_arrow k Q) (arrow_source k Q) a

private theorem encode_original (s : P) :
    encode k Q (mapAlgHom k Symmetrify.of symmetrify_of_obj_bijective s) = b₀ s := by
  suffices (encode k Q).comp (mapAlgHom k Symmetrify.of symmetrify_of_obj_bijective) = b₀ from
    AlgHom.congr_fun this s
  apply algHom_ext_vertexIdempotent_ofArrow k
  · intro i
    rw [AlgHom.comp_apply, mapAlgHom_vertexIdempotent, encode_vertex, symmetrify_of_obj]
  · intro i j a
    rw [AlgHom.comp_apply, mapAlgHom_ofArrow, encode_arrow]
    rfl

-- A path of weight one is a reverse arrow with original paths on either side.
-- The two products become the two path-algebra actions on the generator.
private theorem encode_one_path {i j : Symmetrify Q} (p : Path i j)
    (hp : p.addWeight reverseArrowWeight = 1) :
    ∃ x : V, π (ofPath ⟨i, j, p⟩) = x.val ∧ encode k Q (ofPath ⟨i, j, p⟩) = gen x := by
  induction p with
  | nil => simp at hp
  | @cons j l p a ih =>
    rw [Path.addWeight_cons] at hp
    rw [← ofArrow_mul_ofPath, map_mul, map_mul, encode_arrow]
    rcases a with f | f
    · obtain ⟨x, hx, he⟩ := ih (by simpa only [reverseArrowWeight_inl, add_zero] using hp)
      refine ⟨(ofArrow f : P) • x, ?_, ?_⟩
      · erw [coe_preprojectiveReverseArrowGrade_smul, pathAlgebraToPreprojective_ofArrow, hx]
        rfl
      · rw [RelativeTensorAlgebra.ι_smul, he]
        rfl
    · obtain ⟨q, rfl⟩ := p.addWeight_reverseArrowWeight_eq_zero_iff.mp
        (by simpa only [reverseArrowWeight_inr, Nat.add_eq_right] using hp)
      let s : P := ofPath ⟨i, j, q⟩
      refine ⟨op s • reverseGen k Q f, ?_, ?_⟩
      · erw [coe_preprojectiveReverseArrowGrade_op_smul, unop_op, pathAlgebraToPreprojective_ofPath,
          Prefunctor.mapTotalPath_mk]
        rfl
      · have he := encode_original k Q s
        unfold s at he
        erw [mapAlgHom_ofPath, Prefunctor.mapTotalPath_mk] at he
        erw [RelativeTensorAlgebra.ι_op_smul, he]
        rfl

private theorem encode_one {y : pathAlgebra k (Symmetrify Q)}
    (hy : y ∈ gradeBy k reverseArrowWeight 1) :
    ∃ x : V, π y = x.val ∧ encode k Q y = gen x := by
  rw [gradeBy_eq_span_range] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨⟨i, j, p⟩, hp⟩, rfl⟩ := hy
    exact encode_one_path k Q p hp
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨x, hx, he⟩ := hy
    obtain ⟨w, hw, hf⟩ := hz
    exact ⟨x + w, by simp [hx, he, hw, hf]⟩
  | smul a y _ hy =>
    obtain ⟨x, hx, he⟩ := hy
    exact ⟨a • x, by simp [hx, he]⟩

private theorem encode_relator : encode k Q (preprojectiveRelator k Q) = 0 := by
  obtain ⟨x, hx, he⟩ := encode_one k Q
    (preprojectiveRelator_mem_gradeBy_reverseArrowWeight_one k Q)
  have h : x = 0 := Subtype.ext (hx.symm.trans (preprojectiveMk_preprojectiveRelator k Q))
  rw [he, h, map_zero]

private def toTensor : Π →ₐ[k] T := preprojectiveLift (encode k Q) (encode_relator k Q)

private theorem toTensor_base (s : P) : toTensor k Q (j₀ s) = b₀ s := by
  have h : j₀ = (π).comp (mapAlgHom k Symmetrify.of symmetrify_of_obj_bijective) := by
    apply PathAlgebra.algHom_ext
    intro x
    rw [pathAlgebraToPreprojective_ofPath, AlgHom.comp_apply, mapAlgHom_ofPath]
  rw [h, AlgHom.comp_apply, toTensor, preprojectiveLift_preprojectiveMk, encode_original]

private theorem toTensor_gen (x : V) : toTensor k Q x.val = gen x := by
  obtain ⟨y, hy, h⟩ := (mem_preprojectiveReverseArrowGrade_iff k Q).mp x.property
  obtain ⟨w, hw, he⟩ := encode_one k Q hy
  have hwx : w = x := Subtype.ext (hw.symm.trans h)
  rw [← h, toTensor, preprojectiveLift_preprojectiveMk, he, hwx]

private theorem toTensor_comp_evaluate :
    (toTensor k Q).comp (evaluate k Q) = AlgHom.id k T := by
  apply RelativeTensorAlgebra.hom_ext
  · apply AlgHom.ext
    intro s
    simp only [AlgHom.comp_apply, evaluate_base, toTensor_base, AlgHom.id_apply]
  · apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, evaluate_gen,
      toTensor_gen, AlgHom.id_apply]

private theorem evaluate_comp_toTensor :
    (evaluate k Q).comp (toTensor k Q) = AlgHom.id k Π := by
  have h : (evaluate k Q).comp (encode k Q) = π := by
    apply algHom_ext_vertexIdempotent_ofArrow k
    · intro i
      erw [AlgHom.comp_apply, encode_vertex, evaluate_base, embed_vertex]
    · intro i j a
      rw [AlgHom.comp_apply, encode_arrow]
      rcases a with f | f
      · exact (evaluate_base k Q (ofArrow f)).trans (pathAlgebraToPreprojective_ofArrow k Q f)
      · exact evaluate_gen k Q (reverseGen k Q f)
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := preprojectiveMk_surjective k Q x
  rw [AlgHom.comp_apply, toTensor, preprojectiveLift_preprojectiveMk, AlgHom.id_apply]
  exact AlgHom.congr_fun h y

end PreprojectiveTensor

open PreprojectiveTensor

/-- The preprojective algebra is the relative tensor algebra over the original
path algebra of its reverse-arrow degree-one bimodule. -/
def preprojectiveEquivRelativeTensorAlgebra : Π ≃ₐ[k] T :=
  AlgEquiv.ofAlgHom (toTensor k Q) (evaluate k Q)
    (toTensor_comp_evaluate k Q) (evaluate_comp_toTensor k Q)

local notation "eT" => preprojectiveEquivRelativeTensorAlgebra k Q

/-- The original path algebra maps to the base of the tensor algebra. -/
@[simp↓] theorem preprojectiveEquivRelativeTensorAlgebra_pathAlgebraToPreprojective (s : P) :
    eT (j₀ s) = b₀ s :=
  toTensor_base k Q s

/-- Every degree-one class maps to its tensor generator. -/
@[simp] theorem preprojectiveEquivRelativeTensorAlgebra_apply_coe (x : V) :
    eT x.val = gen x :=
  toTensor_gen k Q x

/-- The inverse embeds the base by the original quiver inclusion. -/
@[simp] theorem preprojectiveEquivRelativeTensorAlgebra_symm_base (s : P) :
    (eT).symm (b₀ s) = j₀ s :=
  evaluate_base k Q s

/-- The inverse sends a tensor generator to its preprojective class. -/
@[simp] theorem preprojectiveEquivRelativeTensorAlgebra_symm_ι (x : V) :
    (eT).symm (gen x) = x.val :=
  evaluate_gen k Q x

open scoped Pointwise

/-- Reverse-arrow degree corresponds to tensor length. The base factor gives
the full path algebra at length zero, and acts on the leftmost tensor factor
at every positive length. -/
theorem map_preprojectiveReverseArrowGrade_preprojectiveEquivRelativeTensorAlgebra (n : ℕ) :
    (G n).map (eT).toAlgHom.toLinearMap =
      LinearMap.range (b₀).toLinearMap * LinearMap.range gen ^ n := by
  have h : (V).map (eT).toAlgHom.toLinearMap = LinearMap.range gen := by
    rw [← LinearMap.range_domRestrict]
    exact congrArg LinearMap.range
      (LinearMap.ext (preprojectiveEquivRelativeTensorAlgebra_apply_coe k Q))
  induction n with
  | zero =>
    rw [pow_zero, mul_one, preprojectiveReverseArrowGrade_zero_eq_range, ← LinearMap.range_comp]
    exact congrArg LinearMap.range
      (LinearMap.ext (preprojectiveEquivRelativeTensorAlgebra_pathAlgebraToPreprojective k Q))
  | succ n ih =>
    rw [← preprojectiveReverseArrowGrade_mul k Q n 1, Submodule.map_mul, ih, h, pow_succ,
      mul_assoc]

/-- Each formal reverse maps to the generator indexed by its class. -/
@[simp↓] theorem preprojectiveEquivRelativeTensorAlgebra_preprojectiveMk_reverse
    {i j : Q} (a : i ⟶ j) :
    eT (π (ofArrow (Quiver.reverse (Symmetrify.of.map a)))) =
      gen ⟨_, preprojectiveMk_reverse_mem_preprojectiveReverseArrowGrade_one k Q a⟩ :=
  preprojectiveEquivRelativeTensorAlgebra_apply_coe k Q (reverseGen k Q a)

/-- The ideal generated by the reverse arrows maps onto the positive tensor ideal,
the two-sided ideal generated by all tensors of length one. -/
theorem map_preprojectiveReverseArrowIdeal_preprojectiveEquivRelativeTensorAlgebra :
    TwoSidedIdeal.map eT (preprojectiveReverseArrowIdeal k Q) =
      TwoSidedIdeal.span (Set.range gen) := by
  apply le_antisymm
  · rw [TwoSidedIdeal.map_le_iff_le_comap, preprojectiveReverseArrowIdeal_le_iff]
    intro i j a
    rw [TwoSidedIdeal.mem_comap, preprojectiveEquivRelativeTensorAlgebra_preprojectiveMk_reverse]
    exact TwoSidedIdeal.subset_span (Set.mem_range_self _)
  · apply TwoSidedIdeal.span_le.mpr
    rintro _ ⟨x, rfl⟩
    apply (TwoSidedIdeal.mem_map_iff_of_surjective (eT).surjective).mpr
    refine ⟨x.val, ?_, preprojectiveEquivRelativeTensorAlgebra_apply_coe k Q x⟩
    rw [← TwoSidedIdeal.mem_asIdeal, preprojectiveReverseArrowIdeal_asIdeal_eq_irrelevant]
    exact HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos x.property

end TauCeti
