/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.DistinctColours
import TauCeti.LinearAlgebra.LinearMap.Ker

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
local notation "qₙ" =>
  (q : QuiverHeckeAlgebra P (n + 1) →ₙₐ[k] CyclotomicQuiverHeckeAlgebra P (n + 1) Λ)
local notation "q₀" => CyclotomicQuiverHeckeAlgebra.mkAlgHom (P := P) (n := n) (Λ := Λ)
local notation "place" => blockMap P 0 n (n + 1) (by omega)
local notation "E" => lastColorIdempotent P n
local notation "C[" i "," j "]" => cornerSubmodule k (E i) (E j)
local notation "D[" i "," j "]" => cornerSubmodule k (qₙ (E i)) (qₙ (E j))
local notation "J" =>
  Submodule.map (AlgHom.toLinearMap place) (LinearMap.ker (AlgHom.toLinearMap q₀))
local notation "L" => blockCyclotomicRelations P Λ 0 n (n + 1) (by omega)
local notation "rightRelations" => blockCyclotomicRightRelations P Λ 0 n (n + 1) (by omega)
local notation "cornerMap[" i "," j "]" => NonUnitalAlgHom.cornerSubmoduleMap qₙ (E i) (E j)
local notation "cut[" i "," j "]" => LinearMap.mulLeftRight k (E i, E j)

private theorem cut_mem_mul_placedIdeal (i j : I) {x : QuiverHeckeAlgebra P (n + 1)}
    (hx : x ∈ L) : cut[i,j] x ∈ C[i,j] * J := by
  rw [blockCyclotomicRelations_def] at hx
  induction hx using Submodule.closure_induction with
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | smul_mem b z hz =>
    obtain ⟨a, ha, rfl⟩ := hz
    have ha' : place a ∈ J := ⟨a, (LinearMap.mem_ker).2
      ((CyclotomicQuiverHeckeAlgebra.mkAlgHom_eq_zero_iff a).2 ha), rfl⟩
    have h := Submodule.mul_mem_mul (mul_mul_mem_cornerSubmodule k (E i) (E j) b) ha'
    simpa only [smul_eq_mul, LinearMap.mulLeftRight_apply, mul_assoc,
      (commute_lastColorIdempotent_blockMap j a).eq] using h

private theorem cut_mem_placedIdeal_mul (i j : I) {x : QuiverHeckeAlgebra P (n + 1)}
    (hx : x ∈ rightRelations) : cut[i,j] x ∈ J * C[i,j] := by
  rw [blockCyclotomicRightRelations_def] at hx
  induction hx using Submodule.closure_induction with
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | smul_mem b z hz =>
    obtain ⟨a, ha, rfl⟩ := hz
    have ha' : place a ∈ J := ⟨a, (LinearMap.mem_ker).2
      ((CyclotomicQuiverHeckeAlgebra.mkAlgHom_eq_zero_iff a).2 ha), rfl⟩
    rw [MulOpposite.smul_eq_mul_unop, LinearMap.mulLeftRight_apply, ← mul_assoc (E i),
      (commute_lastColorIdempotent_blockMap i a).eq, mul_assoc, mul_assoc]
    exact Submodule.mul_mem_mul ha' (by
      simpa only [mul_assoc] using mul_mul_mem_cornerSubmodule k (E i) (E j) b.unop)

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
      refine LinearMap.map_mem_ker_of_comp_eq (AlgHom.toLinearMap place)
        (f' := (CyclotomicQuiverHeckeAlgebra.initialBlockMap P Λ n (n + 1) (by omega)).toLinearMap)
        ?_ hz
      simpa only [AlgHom.comp_toLinearMap] using
        congrArg AlgHom.toLinearMap
          (CyclotomicQuiverHeckeAlgebra.initialBlockMap_comp_mkAlgHom
            (P := P) (Λ := Λ) (n := n) (m := n + 1) (by omega))
    have hle : C[i,j] * J ⊔ J * C[i,j] ≤ LinearMap.ker (AlgHom.toLinearMap q) := by
      rw [LinearMap.le_ker_iff_map, Submodule.map_sup, Submodule.map_mul, Submodule.map_mul,
        LinearMap.le_ker_iff_map.mp hJ]
      simp
    exact LinearMap.mem_ker.mp (hle hx)

/-- The kernel of the restricted quotient map is generated by the two initial-block ideal
actions on the distinct-colour corner. -/
theorem ker_lastColorCornerQuotientMap {i j : I} (hij : i ≠ j) :
    LinearMap.ker (cornerMap[i,j]) =
      (C[i,j] * J ⊔ J * C[i,j]).comap C[i,j].subtype := by
  ext x
  rw [NonUnitalAlgHom.ker_cornerSubmoduleMap, Submodule.mem_comap,
    Submodule.mem_comap, LinearMap.mem_ker, Submodule.subtype_apply]
  exact mkAlgHom_eq_zero_iff_mem_lastColorCornerRelations P Λ n hij x.property

/-- For distinct last colours, quotienting the ordinary corner by the two actions of the
initial-block cyclotomic ideal gives the cyclotomic corner. -/
def lastColorCornerQuotientEquiv {i j : I} (hij : i ≠ j) :
    (C[i,j] ⧸ (C[i,j] * J ⊔ J * C[i,j]).comap C[i,j].subtype) ≃ₗ[k] D[i,j] :=
  Submodule.quotEquivOfEq _ _ (ker_lastColorCornerQuotientMap P Λ n hij).symm ≪≫ₗ
    (cornerMap[i,j]).quotKerEquivOfSurjective
      (NonUnitalAlgHom.cornerSubmoduleMap_surjective qₙ (E i) (E j)
        CyclotomicQuiverHeckeAlgebra.mkAlgHom_surjective)

-- Simplify the representative formulas before simp rewrites the coercion in the corner indices.
/-- The corner quotient equivalence sends the class of an ordinary corner element to its
cyclotomic image in the bundled corner. -/
@[simp↓]
theorem lastColorCornerQuotientEquiv_apply_mk {i j : I} (hij : i ≠ j) (x : C[i,j]) :
    lastColorCornerQuotientEquiv P Λ n hij (Submodule.Quotient.mk x) = cornerMap[i,j] x := by
  rw [lastColorCornerQuotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- The inverse sends the cyclotomic image of an ordinary corner element to its quotient
class. In particular the class is independent of the choice of lift. -/
@[simp↓]
theorem lastColorCornerQuotientEquiv_symm_apply {i j : I} (hij : i ≠ j)
    (x : C[i,j]) :
    (lastColorCornerQuotientEquiv P Λ n hij).symm (cornerMap[i,j] x) =
      Submodule.Quotient.mk x := by
  rw [← lastColorCornerQuotientEquiv_apply_mk P Λ n hij, LinearEquiv.symm_apply_apply]

end TauCeti.KLR.QuiverHeckeAlgebra
