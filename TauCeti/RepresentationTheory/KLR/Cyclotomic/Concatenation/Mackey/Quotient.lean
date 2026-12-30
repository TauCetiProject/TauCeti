/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.DistinctColours
public import TauCeti.RingTheory.Idempotents.Corner.Basic

/-!
# The cyclotomic quotient of a mixed last-colour corner

For distinct last colours, the kernel of the quotient on the ordinary quiver Hecke corner
consists of the sum of the left and right actions of the initial-block cyclotomic ideal.
The relation obtained by taking the last strand to the first position and back preserves its
colour, so it contributes nothing to this corner. The resulting quotient presentation is
the descent step for the mixed induction–restriction comparison.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, equation (5.2) and the proof of Theorem 5.1.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (n : ℕ)

local notation "q" => CyclotomicQuiverHeckeAlgebra.mkAlgHom (P := P) (n := n + 1) (Λ := Λ)
local notation "q₀" => CyclotomicQuiverHeckeAlgebra.mkAlgHom (P := P) (n := n) (Λ := Λ)
local notation "place" => blockMap P 0 n (n + 1) (by omega)
local notation "E" => lastColorIdempotent P n
local notation "C[" i "," j "]" => cornerSubmodule k (E i) (E j)
local notation "D[" i "," j "]" => cornerSubmodule k (q (E i)) (q (E j))
local notation "J" =>
  Submodule.map (AlgHom.toLinearMap place) (LinearMap.ker (AlgHom.toLinearMap q₀))
local notation "L" => blockCyclotomicRelations P Λ 0 n (n + 1) (by omega)
local notation "rightRelations" => blockCyclotomicRightRelations P Λ 0 n (n + 1) (by omega)
local notation "cut[" i "," j "]" => LinearMap.mulLeftRight k (E i, E j)

private theorem cut_mem_mul_placedIdeal (i j : I) {x : QuiverHeckeAlgebra P (n + 1)}
    (hx : x ∈ L) : cut[i,j] x ∈ C[i,j] * J := by
  suffices ∀ b, cut[i,j] (b * x) ∈ C[i,j] * J by simpa only [one_mul] using this 1
  rw [blockCyclotomicRelations_def] at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha, rfl⟩ := hz
    intro b
    have ha' : place a ∈ J := ⟨a, (LinearMap.mem_ker).2
      ((CyclotomicQuiverHeckeAlgebra.mkAlgHom_eq_zero_iff a).2 ha), rfl⟩
    have h := Submodule.mul_mem_mul (mul_mul_mem_cornerSubmodule k (E i) (E j) b) ha'
    simpa only [LinearMap.mulLeftRight_apply, mul_assoc,
      (commute_lastColorIdempotent_blockMap j a).eq] using h
  | zero => simp
  | add x y _ _ hx hy =>
    intro b
    simpa only [mul_add, map_add] using add_mem (hx b) (hy b)
  | smul a x _ hx =>
    intro b
    simpa only [smul_eq_mul, mul_assoc] using hx (b * a)

private theorem cut_mem_placedIdeal_mul (i j : I) {x : QuiverHeckeAlgebra P (n + 1)}
    (hx : x ∈ rightRelations) : cut[i,j] x ∈ J * C[i,j] := by
  suffices ∀ b, cut[i,j] (x * b) ∈ J * C[i,j] by simpa only [mul_one] using this 1
  rw [blockCyclotomicRightRelations_def] at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha, rfl⟩ := hz
    intro b
    have ha' : place a ∈ J := ⟨a, (LinearMap.mem_ker).2
      ((CyclotomicQuiverHeckeAlgebra.mkAlgHom_eq_zero_iff a).2 ha), rfl⟩
    rw [LinearMap.mulLeftRight_apply, ← mul_assoc (E i),
      (commute_lastColorIdempotent_blockMap i a).eq, mul_assoc, mul_assoc]
    exact Submodule.mul_mem_mul ha' (by
      simpa only [mul_assoc] using mul_mul_mem_cornerSubmodule k (E i) (E j) b)
  | zero => simp
  | add x y _ _ hx hy =>
    intro b
    simpa only [add_mul, map_add] using add_mem (hx b) (hy b)
  | smul a x _ hx =>
    intro b
    simpa only [MulOpposite.smul_eq_mul_unop, mul_assoc] using hx (a.unop * b)

/-- The kernel on a distinct-last-colour corner is the sum of the products of that corner
with the placed initial-block cyclotomic ideal on either side. -/
theorem mkAlgHom_eq_zero_iff_mem_lastColorCornerRelations {i j : I} (hij : i ≠ j)
    {x : QuiverHeckeAlgebra P (n + 1)} (hx : x ∈ C[i,j]) :
    q x = 0 ↔ x ∈ C[i,j] * J ⊔ J * C[i,j] := by
  have hfix := (mem_cornerSubmodule_iff k (isIdempotentElem_lastColorIdempotent P n i)
    (isIdempotentElem_lastColorIdempotent P n j)).mp hx
  constructor
  · intro hz
    have h := mkAlgHom_lastColorIdempotent_mul_mul_lastColorIdempotent_eq_zero_iff
      (P := P) (Λ := Λ) hij x
    rw [hfix] at h
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (h.mp hz)
    have hsplit := congrArg cut[i,j] huv
    simp only [map_add, LinearMap.mulLeftRight_apply, hfix] at hsplit
    refine Submodule.mem_sup.mpr ⟨_, cut_mem_mul_placedIdeal P Λ n i j hu,
      _, cut_mem_placedIdeal_mul P Λ n i j hv, hsplit⟩
  · intro hx
    have hJ : J ≤ LinearMap.ker (AlgHom.toLinearMap q) := by
      rintro _ ⟨z, hz, rfl⟩
      have hz' : q₀ z = 0 := LinearMap.mem_ker.mp hz
      rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
        ← CyclotomicQuiverHeckeAlgebra.initialBlockMap_mkAlgHom (by omega), hz', map_zero]
    have hle : C[i,j] * J ⊔ J * C[i,j] ≤ LinearMap.ker (AlgHom.toLinearMap q) := by
      refine sup_le (Submodule.mul_le.mpr ?_) (Submodule.mul_le.mpr ?_)
      · intro a _ b hb
        have hb' : q b = 0 := LinearMap.mem_ker.mp (hJ hb)
        simp [LinearMap.mem_ker, hb']
      · intro a ha b _
        have ha' : q a = 0 := LinearMap.mem_ker.mp (hJ ha)
        simp [LinearMap.mem_ker, ha']
    exact LinearMap.mem_ker.mp (hle hx)

/-- The cyclotomic quotient map restricted to the corner between two last colours. -/
def lastColorCornerQuotientMap (i j : I) : C[i,j] →ₗ[k] D[i,j] :=
  ((AlgHom.toLinearMap q) ∘ₗ C[i,j].subtype).codRestrict D[i,j] (by
    intro x
    have hi := isIdempotentElem_lastColorIdempotent P n i
    have hj := isIdempotentElem_lastColorIdempotent P n j
    have hx := (mem_cornerSubmodule_iff k hi hj).mp x.property
    apply (mem_cornerSubmodule_iff k (hi.map q) (hj.map q)).mpr
    simpa only [map_mul, LinearMap.comp_apply, Submodule.subtype_apply,
      AlgHom.toLinearMap_apply] using congrArg q hx)

/-- On ambient elements the corner map is the cyclotomic quotient map. -/
@[simp]
theorem coe_lastColorCornerQuotientMap_apply (i j : I) (x : C[i,j]) :
    (lastColorCornerQuotientMap P Λ n i j x : CyclotomicQuiverHeckeAlgebra P (n + 1) Λ) =
      q x := (rfl)

/-- Every element of the cyclotomic corner lifts to the ordinary corner with the same colours. -/
theorem lastColorCornerQuotientMap_surjective (i j : I) :
    Function.Surjective (lastColorCornerQuotientMap P Λ n i j) := by
  intro x
  have hi := (isIdempotentElem_lastColorIdempotent P n i).map q
  have hj := (isIdempotentElem_lastColorIdempotent P n j).map q
  have hx := (mem_cornerSubmodule_iff k hi hj).mp x.property
  obtain ⟨y, hy⟩ := CyclotomicQuiverHeckeAlgebra.mkAlgHom_surjective x.val
  refine ⟨⟨E i * y * E j, mul_mul_mem_cornerSubmodule k (E i) (E j) y⟩, Subtype.ext ?_⟩
  simpa only [coe_lastColorCornerQuotientMap_apply, map_mul, hy] using hx

/-- The kernel of the restricted quotient map is generated by the two initial-block ideal
actions on the distinct-colour corner. -/
theorem ker_lastColorCornerQuotientMap {i j : I} (hij : i ≠ j) :
    LinearMap.ker (lastColorCornerQuotientMap P Λ n i j) =
      (C[i,j] * J ⊔ J * C[i,j]).comap C[i,j].subtype := by
  ext x
  rw [Submodule.mem_comap, LinearMap.mem_ker, ← Subtype.coe_inj,
    coe_lastColorCornerQuotientMap_apply, Submodule.coe_zero]
  exact mkAlgHom_eq_zero_iff_mem_lastColorCornerRelations P Λ n hij x.property

/-- For distinct last colours, quotienting the ordinary corner by the two actions of the
initial-block cyclotomic ideal gives the cyclotomic corner. -/
def lastColorCornerQuotientEquiv {i j : I} (hij : i ≠ j) :
    (C[i,j] ⧸ (C[i,j] * J ⊔ J * C[i,j]).comap C[i,j].subtype) ≃ₗ[k] D[i,j] :=
  Submodule.quotEquivOfEq _ _ (ker_lastColorCornerQuotientMap P Λ n hij).symm ≪≫ₗ
    (lastColorCornerQuotientMap P Λ n i j).quotKerEquivOfSurjective
      (lastColorCornerQuotientMap_surjective P Λ n i j)

/-- The corner quotient equivalence sends the class of an ordinary corner element to its
cyclotomic image. -/
@[simp]
theorem coe_lastColorCornerQuotientEquiv_apply_mk {i j : I} (hij : i ≠ j)
    (x : C[i,j]) :
    (lastColorCornerQuotientEquiv P Λ n hij (Submodule.Quotient.mk x) :
      CyclotomicQuiverHeckeAlgebra P (n + 1) Λ) = q x := by
  rw [lastColorCornerQuotientEquiv]
  simp

/-- The inverse sends the cyclotomic image of an ordinary corner element to its quotient
class. In particular the class is independent of the choice of lift. -/
@[simp]
theorem lastColorCornerQuotientEquiv_symm_apply {i j : I} (hij : i ≠ j)
    (x : C[i,j]) :
    (lastColorCornerQuotientEquiv P Λ n hij).symm (lastColorCornerQuotientMap P Λ n i j x) =
      Submodule.Quotient.mk x := by
  apply (lastColorCornerQuotientEquiv P Λ n hij).injective
  rw [LinearEquiv.apply_symm_apply]
  exact Subtype.ext (by simp)

end TauCeti.KLR.QuiverHeckeAlgebra
