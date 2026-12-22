/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.GroupAlgebra.DefectGroup.Reduction
public import TauCeti.RepresentationTheory.GroupAlgebra.Split
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.RepresentationTheory.GroupAlgebra.DefectGroup.DefectZero.Basic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Irreducible.Absolute.Orthogonality
import TauCeti.RepresentationTheory.Lattice
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RingTheory.Idempotents.Jacobson

/-!
# Ordinary characters of blocks of defect zero

Let `O` be a local ring with residue field `k` of characteristic `p`, embedded in a field `K` of
characteristic `0`, and `G` a finite group. A block idempotent `b` of `O[G]` contains the character
`χ` of an absolutely irreducible representation over `K` when `b` acts on it nontrivially, hence as
the identity. If `O` is Henselian, the reduction of `b` in `k[G]` is a block, and it has defect
group `1` exactly when `|G|_p ∣ χ(1)`; then `χ` is the only ordinary character of the block, and
its reduction is the only irreducible Brauer character (Webb, Theorem 9.6.1, p. 161; Martínez,
Corollary 2.9, p. 15). Here `|G|_p`, the `p`-part of `|G|`, is
`ordProj[p] (Nat.card G)`.

The representation is given first by a `G`-stable `O`-lattice `L`, a representation `ρ` on a finite
free `O`-module with `K ⊗_O L` absolutely irreducible. If `|G|_p ∣ χ(1)`, then `c = χ(1) / |G|`
lies in `O`, and so does the idempotent `e_χ = c ∑_g χ(g⁻¹) g` of `χ`. The orthogonality relations
of the matrix coefficients of `ρ` hold over `O` with the constant `c`, hence after every scalar
extension, and they give everything:

* `e_χ` acts on `L` as the identity, and `x e_χ = c ∑_g tr(ρ(g⁻¹) ρ(x)) g` for `x ∈ O[G]`, so a
  central idempotent `f` with `f e_χ = f`, which acts on `L` as `0` or `1`, is `0` or `e_χ`. So
  `e_χ` is a block idempotent, equal to `b`.
* `e_χ = Tr_1^G(a)` for `a = c² ∑_g ρ(g⁻¹)ᵢᵢ g`, so the reduction of `b` has defect group `1`.
* For every field `F` over `O`, the matrix coefficients of `F ⊗_O L` span all matrices, so
  `F ⊗_O L` is absolutely irreducible, and an irreducible representation of `F[G]` on which `e_χ`
  is not zero receives a nonzero map from it. This holds for `F = K` and for `F = k`.

Conversely, if the reduction of `b` has defect group `1`, then `b = Tr_1^G(a)` with `a ∈ O[G]`, so
`1 = ∑_g ρ(g) ρ(a) ρ(g)⁻¹` on `L`, and comparing traces `χ(1) = |G| tr(ρ(a))` with
`tr(ρ(a)) ∈ O`, that is `|G|_p ∣ χ(1)`.

For a principal ideal domain `O` with fraction field `K` every representation over `K` has a stable
lattice, which gives the statements for representations over `K`.

## Main results

* `TauCeti.IsBlockIdempotent.isDefectGroup_bot_iff_ordProj_dvd_finrank`: the criterion for a
  lattice, with the two directions
  `TauCeti.IsBlockIdempotent.isDefectGroup_bot_of_ordProj_dvd_finrank` and
  `TauCeti.IsBlockIdempotent.ordProj_dvd_finrank_of_isDefectGroup_bot`; the first does not need
  `O` Henselian.
* `TauCeti.IsBlockIdempotent.card_smul_eq_of_ordProj_dvd_finrank`: the block idempotent is `e_χ`,
  stated without division as `|G| b = χ(1) ∑_g χ(g⁻¹) g`.
* `Representation.isAbsolutelyIrreducible_baseChange_of_ordProj_dvd_finrank`,
  `TauCeti.IsBlockIdempotent.nonempty_equiv_baseChange_of_ordProj_dvd_finrank`: over every field
  `F` with an `O`-algebra structure, `F ⊗_O L` is absolutely irreducible and the only irreducible
  representation in the block. For `F = k` this is `IBr(B) = {χ⁰}`.
* `TauCeti.IsBlockIdempotent.isDefectGroup_bot_iff_ordProj_dvd_finrank_of_isAbsolutelyIrreducible`,
  `TauCeti.IsBlockIdempotent.nonempty_equiv_of_isDefectGroup_bot`: the criterion and
  `Irr(B) = {χ}` for representations over the fraction field `K`.
* `TauCeti.IsBlockIdempotent.isDefectGroup_bot_iff_exists_ordProj_dvd`: if `K` splits `G`, a block
  has defect group `1` exactly when it contains an ordinary character `χ` with `|G|_p ∣ χ(1)`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Theorem 9.6.1, p. 161.
* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze (2024),
  Corollary 2.9, p. 15.
-/

public section

open Module MonoidAlgebra
open LinearMap (toMatrix)

namespace TauCeti

/-! ### The block idempotent of a character of defect zero -/

section Element

variable {R G L : Type*} [CommRing R] [Group G] [Fintype G] [AddCommGroup L] [Module R L]

/-- The element `c ∑ g, χ(g⁻¹) g` of `R[G]`, for `χ` the character of `ρ`. -/
private noncomputable def charElt (c : R) (ρ : Representation R G L) : MonoidAlgebra R G :=
  ∑ g, single g (c * LinearMap.trace R L (ρ g⁻¹))

omit [Group G] in
private theorem coeff_sum_single (f : G → R) (h : G) :
    (∑ g, single g (f g) : MonoidAlgebra R G).coeff h = f h := by
  classical
  simp [coeff_sum, Finsupp.single_apply]

private theorem mul_charElt (c : R) (ρ : Representation R G L) (x : MonoidAlgebra R G) :
    x * charElt c ρ = ∑ g, single g (c * LinearMap.trace R L (ρ g⁻¹ * ρ.asAlgebraHom x)) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [add_mul, hx, hy, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [map_add, mul_add, map_add, mul_add, single_add]
  | single h r =>
    rw [charElt, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_
    rw [single_mul_single, Equiv.coe_mulLeft, Representation.asAlgebraHom_single, mul_smul_comm,
      ← map_mul, mul_inv_rev, inv_mul_cancel_right, map_smul, smul_eq_mul, mul_left_comm]

private theorem charElt_mul (c : R) (ρ : Representation R G L) (x : MonoidAlgebra R G) :
    charElt c ρ * x = x * charElt c ρ := by
  rw [mul_charElt]
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [mul_add, hx, hy, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ ↦ by rw [map_add, mul_add, map_add, mul_add, single_add]
  | single h r =>
    rw [charElt, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g ↦ ?_
    rw [single_mul_single, Equiv.coe_mulRight, Representation.asAlgebraHom_single, mul_smul_comm,
      map_smul, LinearMap.trace_mul_comm, ← map_mul, mul_inv_rev, mul_inv_cancel_left,
      smul_eq_mul, mul_right_comm, mul_assoc]

end Element

section Relations

variable {R G L : Type*} [CommRing R] [Group G] [Fintype G] [AddCommGroup L] [Module R L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix coefficients of `ρ` satisfy the orthogonality relations with constant `c`, which
stands for `χ(1) / |G|`. -/
private def Rel (β : Basis ι R L) (c : R) (ρ : Representation R G L) : Prop :=
  ∀ i j l m, c * ∑ g, toMatrix β β (ρ g⁻¹) i j * toMatrix β β (ρ g) l m =
    if i = m ∧ j = l then 1 else 0

variable {β : Basis ι R L} {c : R} {ρ : Representation R G L}

private theorem Rel.baseChange (h : Rel β c ρ) (A : Type*) [CommRing A] [Algebra R A] :
    Rel (Algebra.TensorProduct.basis A β) (algebraMap R A c)
      (Representation.baseChange A ρ) := by
  intro i j l m
  have := congrArg (algebraMap R A) (h i j l m)
  simpa [Representation.baseChange_apply, LinearMap.toMatrix_baseChange, apply_ite] using this

/-- Fourier inversion for the elementary matrices. -/
private theorem Rel.sum_smul (h : Rel β c ρ) (i j : ι) :
    ∑ g, (c * toMatrix β β (ρ g⁻¹) i j) • ρ g = Matrix.toLin β β (Matrix.single j i 1) := by
  apply (toMatrix β β).injective
  ext l m
  rw [map_sum, LinearMap.toMatrix_toLin, Matrix.sum_apply]
  simp only [map_smul, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum, h i j l m, Matrix.single_apply]
  simp [and_comm]

private theorem Rel.asAlgebraHom_charElt (h : Rel β c ρ) : ρ.asAlgebraHom (charElt c ρ) = 1 := by
  have hs : ρ.asAlgebraHom (charElt c ρ) =
      ∑ i, ∑ g, (c * toMatrix β β (ρ g⁻¹) i i) • ρ g := by
    rw [charElt, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Representation.asAlgebraHom_single, LinearMap.trace_eq_matrix_trace R β, Matrix.trace,
      Finset.mul_sum, Finset.sum_smul]
    rfl
  simp_rw [hs, h.sum_smul, ← map_sum]
  apply (toMatrix β β).injective
  rw [LinearMap.toMatrix_toLin, LinearMap.toMatrix_one]
  exact Matrix.sum_single_one

/-- `c ∑ g, χ(g⁻¹) g` is a relative trace from the trivial subgroup. -/
private theorem Rel.sum_conj (h : Rel β c ρ) (i : ι) :
    ∑ x, conjRepresentation R G x (∑ g, single g (c * (c * toMatrix β β (ρ g⁻¹) i i))) =
      charElt c ρ := by
  have key (g : G) : c * ∑ x, toMatrix β β (ρ (x⁻¹ * g * x)⁻¹) i i =
      LinearMap.trace R L (ρ g⁻¹) := by
    have hx (x : G) : toMatrix β β (ρ (x⁻¹ * g * x)⁻¹) i i =
        ∑ j, ∑ l, toMatrix β β (ρ g⁻¹) j l *
          (toMatrix β β (ρ x⁻¹) i j * toMatrix β β (ρ x) l i) := by
      have hρ : ρ (x⁻¹ * g * x)⁻¹ = ρ x⁻¹ * (ρ g⁻¹ * ρ x) := by
        rw [← map_mul ρ, ← map_mul ρ]
        exact congrArg ρ (by group)
      rw [hρ, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ mul_left_comm _ _ _
    simp_rw [hx]
    rw [Finset.sum_comm, Finset.mul_sum, LinearMap.trace_eq_matrix_trace R β, Matrix.trace]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_eq_single j]
    · rw [← Finset.mul_sum, mul_left_comm, h i j j i]
      simp
    · intro l _ hl
      rw [← Finset.mul_sum, mul_left_comm, h i j l i]
      simp [hl.symm]
    · simp
  ext g
  rw [charElt]
  rw [coeff_sum_single, ← key g, Finset.mul_sum, Finset.mul_sum, coeff_sum, FunLike.coe_sum,
    Finset.sum_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [coeff_conjRepresentation, coeff_sum_single]

/-- Over a field, a representation satisfying the orthogonality relations is absolutely
irreducible. -/
private theorem Rel.isAbsolutelyIrreducible {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Nonempty ι] {β : Basis ι k V} {c : k} {ρ : Representation k G V} (h : Rel β c ρ) :
    ρ.IsAbsolutelyIrreducible := by
  refine ⟨by rw [finrank_eq_card_basis β]; exact Fintype.card_pos, eq_top_iff.2 fun X _ ↦ ?_⟩
  have hX : X = ∑ j, ∑ i, toMatrix β β X j i •
      Matrix.toLin β β (Matrix.single j i 1) := by
    apply (toMatrix β β).injective
    simp only [map_sum, map_smul, LinearMap.toMatrix_toLin, Matrix.smul_single, smul_eq_mul,
      mul_one]
    exact Matrix.matrix_eq_sum_single _
  rw [hX]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  rw [← h.sum_smul i j]
  exact Submodule.sum_mem _ fun g _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

/-- The formation of `c ∑ g, χ(g⁻¹) g` commutes with scalar extension. -/
private theorem mapRingHom_charElt [Module.Free R L] [Module.Finite R L] (c : R)
    (ρ : Representation R G L) (A : Type*) [CommRing A] [Algebra R A] :
    mapRingHom G (algebraMap R A) (charElt c ρ) =
      charElt (algebraMap R A c) (Representation.baseChange A ρ) := by
  simp [charElt, Representation.baseChange_apply, LinearMap.trace_baseChange]

end Relations

/-- An irreducible representation on which `c ∑ g, χ(g⁻¹) g` does not vanish is equivalent to
`ρ`, if `ρ` is irreducible. -/
private theorem nonempty_equiv_of_asAlgebraHom_charElt_ne_zero {k G V W ι : Type*}
    [Field k]
    [Group G] [Fintype G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [Finite ι] (β : Basis ι k V) {c : k}
    {ρ : Representation k G V} {σ : Representation k G W} (hρ : ρ.IsIrreducible)
    (hσ : σ.IsIrreducible) (h : σ.asAlgebraHom (charElt c ρ) ≠ 0) : Nonempty (ρ.Equiv σ) := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨w, hw⟩ : ∃ w, σ.asAlgebraHom (charElt c ρ) w ≠ 0 := by
    by_contra! h0
    exact h (LinearMap.ext h0)
  have hs : σ.asAlgebraHom (charElt c ρ) w =
      ∑ i, ∑ g, (c * β.repr (ρ g⁻¹ (β i)) i) • σ g w := by
    rw [charElt, map_sum, Finset.sum_comm, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Representation.asAlgebraHom_single, LinearMap.trace_eq_matrix_trace k β, Matrix.trace,
      Finset.mul_sum, LinearMap.smul_apply, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs ▸ hw)
  let f : V →ₗ[k] W := ∑ g, (c • (β.coord i ∘ₗ ρ g⁻¹)).smulRight (σ g w)
  have hf (v : V) : f v = ∑ g, (c * β.repr (ρ g⁻¹ v) i) • σ g w := by simp [f]
  let F : ρ.IntertwiningMap σ := f.intertwiningMap_of_isIntertwiningMap ρ σ fun h v ↦ by
    rw [hf, hf, map_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_).symm
    rw [map_smul, Equiv.coe_mulLeft, mul_inv_rev, map_mul, map_mul, mul_apply_eq_comp,
      mul_apply_eq_comp, ← mul_apply_eq_comp (ρ h⁻¹), ← map_mul, inv_mul_cancel, map_one,
      one_apply_eq_self]
  have := hρ
  have := hσ
  refine Representation.IsIrreducible.nonempty_equiv_of_ne_zero F fun h0 ↦ hi ?_
  rw [← hf]
  exact congrArg (fun F' : ρ.IntertwiningMap σ ↦ F' (β i)) h0

/-! ### Lattices in absolutely irreducible representations -/

section Lattice

private theorem eq_of_smul_one_eq {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Nontrivial V] {a b : k} (h : a • (1 : End k V) = b • 1) : a = b := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact smul_left_injective k hv (by simpa using congrArg (fun T : End k V ↦ T v) h)

variable {O G L : Type*} [CommRing O] [Group G] [AddCommGroup L] [Module O L]
  [Module.Free O L] [Module.Finite O L] {ρ : Representation O G L} (K : Type*) [Field K]
  [Algebra O K] [FaithfulSMul O K]

omit [Module.Finite O L] in
/-- A central idempotent acts as `0` or `1` on a lattice in an absolutely irreducible
representation. -/
private theorem asAlgebraHom_eq_zero_or_one
    (hρ : (Representation.baseChange K ρ).IsAbsolutelyIrreducible)
    {f : MonoidAlgebra O G} (hf : IsIdempotentElem f)
    (hfc : f ∈ Subalgebra.center O (MonoidAlgebra O G)) :
    ρ.asAlgebraHom f = 0 ∨ ρ.asAlgebraHom f = 1 := by
  have := hρ.isIrreducible.nontrivial
  have hcomm (g : G) : Commute ((ρ.asAlgebraHom f).baseChange K)
      (Representation.baseChange K ρ g) := by
    have h : Commute (ρ.asAlgebraHom f) (ρ g) := by
      rw [← ρ.asAlgebraHom_of g]
      exact Commute.map (show Commute f (of O G g) from (Subalgebra.mem_center_iff.1 hfc _).symm) _
    rw [Representation.baseChange_apply]
    exact h.map (Module.End.baseChangeHom O K L)
  obtain ⟨c, hc⟩ := Representation.exists_smul_eq_of_commute_of_span_range_eq_top
    hρ.span_range_eq_top hcomm
  have hidem : IsIdempotentElem ((ρ.asAlgebraHom f).baseChange K) :=
    (hf.map ρ.asAlgebraHom).map (Module.End.baseChangeHom O K L)
  have hcc : IsIdempotentElem c := by
    rw [← hc, IsIdempotentElem, smul_mul_smul_comm, one_mul] at hidem
    exact eq_of_smul_one_eq hidem
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 hcc with rfl | rfl
  · exact .inl ((LinearMap.baseChange_inj (R := O) (S := K) (M := L) (N := L)).1
      (by simpa using hc.symm))
  · exact .inr ((LinearMap.baseChange_inj (R := O) (S := K) (M := L) (N := L)).1
      (by simpa [Module.End.one_eq_id] using hc.symm))

omit [Module.Finite O L] in
/-- **Primitivity of the idempotent of a character of defect zero**: `c ∑ g, χ(g⁻¹) g` is a block
idempotent when the matrix coefficients satisfy the orthogonality relations with constant `c`. -/
private theorem isPrimitiveIdempotent_charElt [Fintype G]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : Basis ι O L} {c : O} (h : Rel β c ρ)
    (hρ : (Representation.baseChange K ρ).IsAbsolutelyIrreducible) :
    IsBlockIdempotent (⟨charElt c ρ, Subalgebra.mem_center_iff.2 fun x ↦ (charElt_mul c ρ x).symm⟩ :
      Subalgebra.center O (MonoidAlgebra O G)) := by
  have hzero (x : MonoidAlgebra O G) (hx : ρ.asAlgebraHom x = 0) : x * charElt c ρ = 0 := by
    simp [mul_charElt, hx]
  have hone (x : MonoidAlgebra O G) (hx : ρ.asAlgebraHom x = 1) :
      x * charElt c ρ = charElt c ρ := by
    rw [mul_charElt, hx]
    simp [charElt]
  have := hρ.isIrreducible.nontrivial
  refine isPrimitiveIdempotent_of_eq_zero_or_eq ?_ ?_ fun f hf _ hfe ↦ ?_
  · exact Subtype.ext (hone _ h.asAlgebraHom_charElt)
  · intro h0
    have h1 := h.asAlgebraHom_charElt
    rw [show charElt c ρ = 0 from congrArg Subtype.val h0, map_zero] at h1
    have h2 := congrArg (Module.End.baseChangeHom O K L) h1
    rw [map_zero, map_one] at h2
    exact zero_ne_one h2
  · have hfe' : (f : MonoidAlgebra O G) * charElt c ρ = f := congrArg Subtype.val hfe
    rcases asAlgebraHom_eq_zero_or_one K hρ (hf.map (Subalgebra.val _)) f.property with h0 | h1
    · exact .inl (Subtype.ext (hfe'.symm.trans (hzero _ h0)))
    · exact .inr (Subtype.ext (hfe'.symm.trans (hone _ h1)))

end Lattice

section Arithmetic

variable {O : Type*} [CommRing O] [IsLocalRing O] {p : ℕ} [Fact p.Prime]
  [CharP (IsLocalRing.ResidueField O) p]

omit [Fact p.Prime] in
private theorem isUnit_natCast_iff (n : ℕ) : IsUnit (n : O) ↔ ¬ p ∣ n := by
  rw [← CharP.cast_eq_zero_iff (IsLocalRing.ResidueField O) p,
    ← map_natCast (IsLocalRing.residue O),
    IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]

/-- `n / N` lies in `O` exactly when the `p`-part of `N` divides `n`. -/
private theorem exists_mul_natCast_eq_iff (K : Type*) [Field K] [CharZero K] [Algebra O K]
    [FaithfulSMul O K] {N n : ℕ} (hN : N ≠ 0) :
    (∃ c : O, c * N = n) ↔ ordProj[p] N ∣ n := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨d, N', n', hcop, rfl, rfl⟩ :
        ∃ d N' n' : ℕ, N'.Coprime n' ∧ N = N' * d ∧ n = n' * d := by
      obtain ⟨N', n', h, h1, h2⟩ := Nat.exists_coprime N n
      exact ⟨_, N', n', h, h1, h2⟩
    have hd0 : (d : K) ≠ 0 := by
      rintro h
      exact hN (by simp [Nat.cast_eq_zero.1 h])
    have hc' : c * N' = n' := by
      apply FaithfulSMul.algebraMap_injective O K
      have := congrArg (algebraMap O K) hc
      push_cast [map_mul, map_natCast] at this ⊢
      exact mul_right_cancel₀ hd0 (by rw [mul_assoc, this])
    have hp : ¬ p ∣ N' := by
      intro hpN
      have hpn : ¬ p ∣ n' := fun h ↦
        (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 (hcop ▸ Nat.dvd_gcd hpN h))
      rw [← isUnit_natCast_iff (O := O), ← hc'] at hpn
      exact (isUnit_natCast_iff (O := O) N').1 (isUnit_of_mul_isUnit_right hpn) hpN
    refine Dvd.dvd.mul_left (Nat.Coprime.dvd_of_dvd_mul_left ?_ (Nat.ordProj_dvd (N' * d) p)) n'
    exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hp)
  · rintro ⟨d, rfl⟩
    obtain ⟨u, hu⟩ := (isUnit_natCast_iff (O := O) (p := p) (ordCompl[p] N)).2
      (Nat.not_dvd_ordCompl Fact.out hN)
    refine ⟨d * ↑u⁻¹, ?_⟩
    have hN' : (N : O) = (ordProj[p] N : ℕ) * u := by
      rw [hu, ← Nat.cast_mul, Nat.ordProj_mul_ordCompl_eq_self]
    rw [hN', Nat.cast_mul]
    linear_combination ((ordProj[p] N : ℕ) * d : O) * u.inv_mul

end Arithmetic

/-! ### Defect zero through a lattice -/

section Main

open _root_.IsLocalRing

variable {O G L : Type*} [CommRing O] [IsLocalRing O] [Group G] [AddCommGroup L]
  [Module O L] [Module.Free O L] [Module.Finite O L] {ρ : Representation O G L} (K : Type*)
  [Field K] [CharZero K] [Algebra O K] [FaithfulSMul O K] {p : ℕ} [Fact p.Prime]
  [CharP (ResidueField O) p]

include K in
/-- If `|G|_p ∣ χ(1)`, the orthogonality relations hold over `O` with the constant `χ(1) / |G|`. -/
private theorem exists_rel [Fintype G]
    (hρ : (Representation.baseChange K ρ).IsAbsolutelyIrreducible)
    (h : ordProj[p] (Nat.card G) ∣ finrank O L) :
    ∃ c : O, c * Nat.card G = finrank O L ∧ Rel (finBasis O L) c ρ := by
  have hG : (Nat.card G : K) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  obtain ⟨c, hc⟩ := (exists_mul_natCast_eq_iff (O := O) (p := p) K Nat.card_pos.ne').2 h
  refine ⟨c, hc, fun i j l m ↦ FaithfulSMul.algebraMap_injective O K (mul_right_cancel₀ hG ?_)⟩
  have hc' : algebraMap O K c * Nat.card G = finrank O L := by
    simpa using congrArg (algebraMap O K) hc
  have key := hρ.finrank_mul_sum_toMatrix_mul (Algebra.TensorProduct.basis K (finBasis O L)) i j l m
  rw [finrank_baseChange, ← hc'] at key
  simp only [Representation.baseChange_apply, LinearMap.toMatrix_baseChange, Matrix.map_apply,
    ← map_mul, ← map_sum] at key
  rw [map_mul, mul_right_comm, key]
  split_ifs <;> simp

namespace IsBlockIdempotent

variable {b : Subalgebra.center O (MonoidAlgebra O G)}

private theorem exists_rel_and_eq [Fintype G] (hb : IsBlockIdempotent b)
    (hρ : (Representation.baseChange K ρ).IsAbsolutelyIrreducible)
    (hbρ : ρ.asAlgebraHom b ≠ 0) (h : ordProj[p] (Nat.card G) ∣ finrank O L) :
    ∃ c : O, c * Nat.card G = finrank O L ∧ Rel (finBasis O L) c ρ ∧
      (b : MonoidAlgebra O G) = charElt c ρ := by
  obtain ⟨c, hc, hr⟩ := exists_rel K hρ h
  refine ⟨c, hc, hr, congrArg Subtype.val (hb.eq_of_commute_of_mul_ne_zero
    (isPrimitiveIdempotent_charElt K hr hρ) (Commute.all _ _) fun h0 ↦ hbρ ?_)⟩
  have h1 := congrArg (fun x ↦ ρ.asAlgebraHom (Subtype.val x)) h0
  simpa [hr.asAlgebraHom_charElt] using h1

/-- **The block idempotent of a character of defect zero.** Let `χ` be the character of an
absolutely irreducible representation with an `O`-form on which the block idempotent `b` of `O[G]`
acts nontrivially. If `|G|_p ∣ χ(1)`, then `b = (χ(1) / |G|) ∑ g, χ(g⁻¹) g`, stated without
division. -/
theorem card_smul_eq_of_ordProj_dvd_finrank [Fintype G] (hb : IsBlockIdempotent b)
    (hρ : (Representation.baseChange K ρ).IsAbsolutelyIrreducible)
    (hbρ : ρ.asAlgebraHom b ≠ 0) (h : ordProj[p] (Nat.card G) ∣ finrank O L) :
    Nat.card G • (b : MonoidAlgebra O G) =
      ∑ g, single g (finrank O L * LinearMap.trace O L (ρ g⁻¹)) := by
  obtain ⟨c, hc, -, hbc⟩ := hb.exists_rel_and_eq K hρ hbρ h
  rw [hbc, charElt, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [smul_single, nsmul_eq_mul, ← mul_assoc, mul_comm _ c, hc]

/-- **Characters of degree divisible by `|G|_p` lie in blocks of defect zero.** Let `χ` be the
character of an absolutely irreducible representation with an `O`-form on which the block
idempotent `b` of `O[G]` acts nontrivially. If `|G|_p ∣ χ(1)`, then the reduction of `b` has defect
group `1` (Webb, Theorem 9.6.1, p. 161). -/
theorem isDefectGroup_bot_of_ordProj_dvd_finrank [Finite G] (hb : IsBlockIdempotent b)
    (hρ : (Representation.baseChange K ρ).IsAbsolutelyIrreducible)
    (hbρ : ρ.asAlgebraHom b ≠ 0) (h : ordProj[p] (Nat.card G) ∣ finrank O L) :
    IsDefectGroup (ResidueField O) p
      (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) ⊥ := by
  let _ := Fintype.ofFinite G
  obtain ⟨c, -, hr, hbc⟩ := hb.exists_rel_and_eq K hρ hbρ h
  have hbc' : (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) =
      charElt (algebraMap O (ResidueField O) c) (Representation.baseChange (ResidueField O) ρ) := by
    rw [coe_centerMapRingHom, hbc, ← mapRingHom_charElt]
    rfl
  have hpos : 0 < finrank O L := by simpa using hρ.finrank_pos
  have : Nonempty (Fin (finrank O L)) := ⟨⟨0, hpos⟩⟩
  have hr' := hr.baseChange (ResidueField O)
  have hblock : IsBlockIdempotent (centerMapRingHom G (residue O) b) := by
    convert isPrimitiveIdempotent_charElt (ResidueField O) hr'
      (hr'.baseChange (ResidueField O)).isAbsolutelyIrreducible
  rw [hblock.isDefectGroup_bot_iff, hbc']
  exact ⟨_, hr'.sum_conj ⟨0, hpos⟩⟩

/-- If the reduction of a block `b` of `O[G]` has defect group `1`, then `b = Tr_1^G(a)` for some
`a ∈ O[G]`. -/
private theorem exists_sum_conjRepresentation_eq [Fintype G] [HenselianRing O (maximalIdeal O)]
    (hb : IsBlockIdempotent b)
    (hD : IsDefectGroup (ResidueField O) p
      (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) ⊥) :
    ∃ a : MonoidAlgebra O G, ∑ g : G, conjRepresentation O G g a = b := by
  have hblock := (isBlockIdempotent_centerMapRingHom_iff (maximalIdeal O) residue_surjective
    ker_residue hb.isIdempotentElem).2 hb
  let z : conjInvariants O (⊤ : Subgroup G) := ⟨b, center_le_conjInvariants ⊤ b.property⟩
  have hz : z ∈ relTraceIdeal O (le_top : (⊥ : Subgroup G) ≤ ⊤) := by
    rw [mem_relTraceIdeal_iff_conjInvariantsMap_mem (π := residue O) residue_surjective
      (by rw [ker_residue, ringJacobson_eq_maximalIdeal])
      hb.isPrimitiveIdempotent_conjInvariants.isIdempotentElem]
    have hzb : conjInvariantsMap (residue O) ⊤ z =
        ⟨centerMapRingHom G (residue O) b, center_le_conjInvariants ⊤ (Subtype.property _)⟩ :=
      Subtype.ext (by rw [coe_conjInvariantsMap, coe_centerMapRingHom])
    rw [hzb]
    exact ((TauCeti.isDefectGroup_iff_minimal hblock.isPrimitiveIdempotent_conjInvariants).1
      hD).prop
  obtain ⟨a, ha⟩ := (mem_relTraceIdeal_iff le_top).1 hz
  exact ⟨a, (coe_relTrace_bot_top a).symm.trans (congrArg Subtype.val ha)⟩

/-- **Characters of blocks of defect zero have degree divisible by `|G|_p`.** Let `O` be a
Henselian local ring and `b` a block idempotent of `O[G]` whose reduction has defect group `1`. If
`b` acts nontrivially on an `O`-form of an absolutely irreducible representation of character `χ`,
then `|G|_p ∣ χ(1)`. -/
theorem ordProj_dvd_finrank_of_isDefectGroup_bot [Finite G] [HenselianRing O (maximalIdeal O)]
    (hb : IsBlockIdempotent b) (hρ : (Representation.baseChange K ρ).IsAbsolutelyIrreducible)
    (hbρ : ρ.asAlgebraHom b ≠ 0)
    (hD : IsDefectGroup (ResidueField O) p
      (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) ⊥) :
    ordProj[p] (Nat.card G) ∣ finrank O L := by
  let _ := Fintype.ofFinite G
  obtain ⟨a, ha⟩ := hb.exists_sum_conjRepresentation_eq hD
  have hone : ρ.asAlgebraHom b = 1 :=
    (asAlgebraHom_eq_zero_or_one K hρ hb.isIdempotentElem_val b.property).resolve_left hbρ
  have hsum : ∑ g, ρ g * ρ.asAlgebraHom a * ρ g⁻¹ = 1 := by
    rw [← hone, ← ha, map_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [conjRepresentation_apply_eq_mul, map_mul, map_mul, Representation.asAlgebraHom_of,
      Representation.asAlgebraHom_of]
  have key := hρ.finrank_smul_sum_conj ((ρ.asAlgebraHom a).baseChange K)
  have hsum' : ∑ g, Representation.baseChange K ρ g *
      (ρ.asAlgebraHom a).baseChange K *
        Representation.baseChange K ρ g⁻¹ = 1 := by
    have h' := congrArg (Module.End.baseChangeHom O K L) hsum
    rw [map_one, map_sum] at h'
    refine .trans (Finset.sum_congr rfl fun g _ ↦ ?_) h'
    rw [map_mul, map_mul, Representation.baseChange_apply, Representation.baseChange_apply]
    rfl
  have := hρ.isIrreducible.nontrivial
  rw [hsum', finrank_baseChange, LinearMap.trace_baseChange] at key
  have hK := eq_of_smul_one_eq key
  refine (exists_mul_natCast_eq_iff (O := O) K Nat.card_pos.ne').1
    ⟨LinearMap.trace O L (ρ.asAlgebraHom a),
      FaithfulSMul.algebraMap_injective O K ?_⟩
  rw [map_mul, map_natCast, map_natCast, mul_comm]
  exact hK.symm

/-- **Defect zero is read off from character degrees**, for a representation given by a lattice.
Let `O` be a Henselian local ring with residue field of characteristic `p`, and `χ` the character
of an absolutely irreducible representation with an `O`-form on which the block idempotent `b` of
`O[G]` acts nontrivially. The reduction of `b` has defect group `1` exactly when `|G|_p ∣ χ(1)`
(Webb, Theorem 9.6.1, p. 161; Martínez, Corollary 2.9, p. 15). -/
theorem isDefectGroup_bot_iff_ordProj_dvd_finrank [Finite G] [HenselianRing O (maximalIdeal O)]
    (hb : IsBlockIdempotent b) (hρ : (Representation.baseChange K ρ).IsAbsolutelyIrreducible)
    (hbρ : ρ.asAlgebraHom b ≠ 0) :
    IsDefectGroup (ResidueField O) p
      (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) ⊥ ↔
        ordProj[p] (Nat.card G) ∣ finrank O L :=
  ⟨hb.ordProj_dvd_finrank_of_isDefectGroup_bot K hρ hbρ,
    hb.isDefectGroup_bot_of_ordProj_dvd_finrank K hρ hbρ⟩

/-- **Every scalar extension of a lattice of defect zero is absolutely irreducible.** If
`K ⊗_O L` is absolutely irreducible, of dimension divisible by `|G|_p`, then so is `F ⊗_O L` for
every field `F` with an `O`-algebra structure, in particular for the residue field of `O`. -/
theorem _root_.Representation.isAbsolutelyIrreducible_baseChange_of_ordProj_dvd_finrank [Finite G]
    (hρ : (Representation.baseChange K ρ).IsAbsolutelyIrreducible)
    (h : ordProj[p] (Nat.card G) ∣ finrank O L) (F : Type*) [Field F] [Algebra O F] :
    (Representation.baseChange F ρ).IsAbsolutelyIrreducible := by
  let _ := Fintype.ofFinite G
  obtain ⟨c, -, hr⟩ := exists_rel K hρ h
  have : Nonempty (Fin (finrank O L)) := ⟨⟨0, by simpa using hρ.finrank_pos⟩⟩
  exact (hr.baseChange F).isAbsolutelyIrreducible

/-- **A block of defect zero has one irreducible representation.** If the block idempotent `b` of
`O[G]` acts nontrivially on `L`, with `K ⊗_O L` absolutely irreducible of dimension divisible by
`|G|_p`, then for every field `F` with an `O`-algebra structure, every irreducible representation
of `G` over `F` on which `b` acts nontrivially is equivalent to `F ⊗_O L`. For the residue field of
`O` this is `IBr(B) = {χ⁰}` (Webb, Theorem 9.6.1, p. 161). -/
theorem nonempty_equiv_baseChange_of_ordProj_dvd_finrank [Finite G] (hb : IsBlockIdempotent b)
    (hρ : (Representation.baseChange K ρ).IsAbsolutelyIrreducible)
    (hbρ : ρ.asAlgebraHom b ≠ 0) (h : ordProj[p] (Nat.card G) ∣ finrank O L)
    {F W : Type*} [Field F] [Algebra O F] [AddCommGroup W] [Module F W]
    {σ : Representation F G W} (hσ : σ.IsIrreducible)
    (hbσ : σ.asAlgebraHom (centerMapRingHom G (algebraMap O F) b) ≠ 0) :
    Nonempty (σ.Equiv (Representation.baseChange F ρ)) := by
  let _ := Fintype.ofFinite G
  obtain ⟨c, -, -, hbc⟩ := hb.exists_rel_and_eq K hρ hbρ h
  rw [coe_centerMapRingHom, hbc, mapRingHom_charElt] at hbσ
  exact (nonempty_equiv_of_asAlgebraHom_charElt_ne_zero
    (Algebra.TensorProduct.basis F (finBasis O L))
    (Representation.isAbsolutelyIrreducible_baseChange_of_ordProj_dvd_finrank K hρ h
      F).isIrreducible hσ hbσ).map (·.symm)

end IsBlockIdempotent

end Main

/-! ### Ordinary characters -/

section Splitting

open CategoryTheory

variable {K : Type*} [Field K] {G : Type*} [Group G] [Finite G]

/-- **Irreducible representations over a splitting field are absolutely irreducible**: if every
simple finite-dimensional representation of `G` over `K` has a one-dimensional endomorphism space,
then every irreducible finite-dimensional representation is absolutely irreducible. -/
theorem _root_.Representation.IsIrreducible.isAbsolutelyIrreducible_of_scalarSchur
    (hK : ∀ V : FDRep K G, Simple V → finrank K (V ⟶ V) = 1) {V : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {χ : Representation K G V} (hχ : χ.IsIrreducible) :
    χ.IsAbsolutelyIrreducible := by
  refine hχ.isAbsolutelyIrreducible_of_algebraMap_intertwiningMap_surjective ?_
  have : IsSimpleModule (MonoidAlgebra K G) χ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule χ).1 hχ
  have h := (Algebra.finrank_eq_one_iff_bijective_algebraMap.1
    (finrank_end_eq_one_of_scalarSchur hK χ.asModule)).2
  intro f
  obtain ⟨c, hc⟩ := h (Representation.IntertwiningMap.equivAlgEnd χ f)
  exact ⟨c, (Representation.IntertwiningMap.equivAlgEnd χ).injective
    (by rw [← hc, AlgEquiv.commutes])⟩

/-- A nonzero idempotent of `K[G]`, `K` of characteristic `0`, acts nontrivially on some
irreducible representation. -/
private theorem exists_isIrreducible_asAlgebraHom_ne_zero {e : MonoidAlgebra K G}
    (he : IsIdempotentElem e) (h0 : e ≠ 0) :
    ∃ (n : ℕ) (χ : Representation K G (Fin n → K)), χ.IsIrreducible ∧ χ.asAlgebraHom e ≠ 0 := by
  obtain ⟨I, hI, heI⟩ : ∃ I : Submodule (MonoidAlgebra K G) (MonoidAlgebra K G),
      IsCoatom I ∧ e ∉ I := by
    by_contra! h
    exact h0 (IsIdempotentElem.eq_zero_of_mem_jacobson he (Submodule.mem_sInf.2 fun I hI ↦ h I hI))
  let M := MonoidAlgebra K G ⧸ I
  have : IsSimpleModule (MonoidAlgebra K G) M := isSimpleModule_iff_isCoatom.2 hI
  let σ := _root_.Representation.ofModule' (k := K) (G := G) M
  have hσ : σ.IsIrreducible := (TauCeti.Representation.isIrreducible_ofModule'_iff M).2 this
  have : Module.Finite K M := Module.Finite.trans (MonoidAlgebra K G) M
  let φ := (finBasis K M).equivFun
  let χ : Representation K G (Fin (finrank K M) → K) := (φ.conjRingEquiv : _ →* _).comp σ
  let E : σ.Equiv χ := .mk φ fun g ↦ by ext; simp [χ]
  refine ⟨_, χ, E.isIrreducible hσ, fun hχ ↦ heI ?_⟩
  have h1 := E.apply_asAlgebraHom e (Submodule.Quotient.mk 1)
  rw [hχ, LinearMap.zero_apply, map_eq_zero_iff E E.injective,
    TauCeti.Representation.asAlgebraHom_ofModule'_apply, ← Submodule.Quotient.mk_smul,
    smul_eq_mul, mul_one] at h1
  exact (Submodule.Quotient.mk_eq_zero I).1 h1

end Splitting

section Ordinary

open _root_.IsLocalRing CategoryTheory

variable {O K G V : Type*} [CommRing O] [IsLocalRing O] [IsDomain O] [IsPrincipalIdealRing O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K] [Group G] [Finite G]
  [AddCommGroup V] [Module K V] {χ : Representation K G V} {p : ℕ} [Fact p.Prime]
  [CharP (ResidueField O) p]

omit [IsLocalRing O] [CharZero K] in
variable (O) in
/-- Every finite-dimensional representation of `G` over the fraction field is defined over `O`. -/
private theorem exists_equiv_baseChange {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (χ : Representation K G V) :
    ∃ (n : ℕ) (ρ : Representation O G (Fin n → O)),
      Nonempty ((Representation.baseChange K ρ).Equiv χ) := by
  let _ : Module O V := Module.compHom V (algebraMap O K)
  have : IsScalarTower O K V := .of_algebraMap_smul fun _ _ ↦ rfl
  obtain ⟨L, hL⟩ := exists_isFullLattice_subrepresentation (O := O) K χ
  have : Module.Finite O L.toSubmodule := Submodule.IsLattice.finite K _
  have : Module.Free O L.toSubmodule := Submodule.IsLattice.free K _
  let φ := (finBasis O L.toSubmodule).equivFun
  let ρ : Representation O G (Fin (finrank O L.toSubmodule) → O) :=
    (φ.conjRingEquiv : _ →* _).comp L.toRepresentation
  let E : L.toRepresentation.Equiv ρ := .mk φ fun g ↦ by ext; simp [ρ]
  exact ⟨_, ρ, ⟨(E.symm.baseChange K).trans L.rationalizationEquiv⟩⟩

omit [IsLocalRing O] [IsDomain O] [IsPrincipalIdealRing O] [CharZero K] [IsFractionRing O K]
  [Finite G] in
/-- An element of `O[G]` acting nontrivially on `χ` acts nontrivially on an `O`-form of `χ`. -/
private theorem asAlgebraHom_ne_zero_of_equiv_baseChange {L : Type*} [AddCommGroup L] [Module O L]
    {ρ : Representation O G L} (E : (Representation.baseChange K ρ).Equiv χ)
    {x : MonoidAlgebra O G} (h : χ.asAlgebraHom (mapRingHom G (algebraMap O K) x) ≠ 0) :
    ρ.asAlgebraHom x ≠ 0 := by
  refine fun h0 ↦ h (LinearMap.ext fun v ↦ ?_)
  have h1 : (Representation.baseChange K ρ).asAlgebraHom (mapRingHom G (algebraMap O K) x) = 0 :=
    (ρ.asAlgebraHom_baseChange_mapAlgHom (A := K) x).trans (by rw [h0, LinearMap.baseChange_zero])
  have h2 := E.apply_asAlgebraHom (mapRingHom G (algebraMap O K) x) (E.symm v)
  rw [h1, LinearMap.zero_apply, map_zero] at h2
  simpa using h2.symm

namespace IsBlockIdempotent

variable {b : Subalgebra.center O (MonoidAlgebra O G)}

/-- **Defect zero is read off from character degrees.** Let `O` be a Henselian local principal
ideal domain with residue field of characteristic `p` and fraction field `K` of characteristic `0`,
for instance a complete discrete valuation ring, and `χ` an absolutely irreducible representation
over `K` on which the block idempotent `b` of `O[G]` acts nontrivially. The reduction of `b` has
defect group `1` exactly when `|G|_p ∣ χ(1)` (Webb, Theorem 9.6.1, p. 161; Martínez,
Corollary 2.9, p. 15). -/
theorem isDefectGroup_bot_iff_ordProj_dvd_finrank_of_isAbsolutelyIrreducible
    [HenselianRing O (maximalIdeal O)] (hb : IsBlockIdempotent b)
    (hχ : χ.IsAbsolutelyIrreducible)
    (hbχ : χ.asAlgebraHom (centerMapRingHom G (algebraMap O K) b) ≠ 0) :
    IsDefectGroup (ResidueField O) p
      (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) ⊥ ↔
        ordProj[p] (Nat.card G) ∣ finrank K V := by
  have := hχ.finiteDimensional
  obtain ⟨n, ρ, ⟨E⟩⟩ := exists_equiv_baseChange O χ
  rw [coe_centerMapRingHom] at hbχ
  rw [hb.isDefectGroup_bot_iff_ordProj_dvd_finrank K (E.isAbsolutelyIrreducible_iff.2 hχ)
    (asAlgebraHom_ne_zero_of_equiv_baseChange E hbχ), ← E.toLinearEquiv.finrank_eq,
    finrank_baseChange]

/-- **`Irr(B) = {χ}` for a block of defect zero.** If the reduction of the block idempotent `b` of
`O[G]` has defect group `1` and `b` acts nontrivially on the absolutely irreducible representation
`χ` over `K`, then every irreducible representation over `K` on which `b` acts nontrivially is
equivalent to `χ` (Webb, Theorem 9.6.1, p. 161; Martínez, Corollary 2.9, p. 15). -/
theorem nonempty_equiv_of_isDefectGroup_bot [HenselianRing O (maximalIdeal O)]
    (hb : IsBlockIdempotent b) (hχ : χ.IsAbsolutelyIrreducible)
    (hbχ : χ.asAlgebraHom (centerMapRingHom G (algebraMap O K) b) ≠ 0)
    (hD : IsDefectGroup (ResidueField O) p
      (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) ⊥)
    {W : Type*} [AddCommGroup W] [Module K W] {ψ : Representation K G W} (hψ : ψ.IsIrreducible)
    (hbψ : ψ.asAlgebraHom (centerMapRingHom G (algebraMap O K) b) ≠ 0) :
    Nonempty (ψ.Equiv χ) := by
  have h := (hb.isDefectGroup_bot_iff_ordProj_dvd_finrank_of_isAbsolutelyIrreducible hχ hbχ).1 hD
  have := hχ.finiteDimensional
  obtain ⟨n, ρ, ⟨E⟩⟩ := exists_equiv_baseChange O χ
  rw [← E.toLinearEquiv.finrank_eq, finrank_baseChange] at h
  rw [coe_centerMapRingHom] at hbχ
  exact (hb.nonempty_equiv_baseChange_of_ordProj_dvd_finrank K
    (E.isAbsolutelyIrreducible_iff.2 hχ) (asAlgebraHom_ne_zero_of_equiv_baseChange E hbχ) h hψ
    hbψ).map (·.trans E)

/-- **Blocks of defect zero contain a character of degree divisible by `|G|_p`.** Let `O` be a
Henselian local principal ideal domain with residue field `k` of characteristic `p`, whose fraction
field `K`, of characteristic `0`, splits `G`. A block of `O[G]` has defect group `1` exactly when it
contains an ordinary irreducible character `χ` with `|G|_p ∣ χ(1)` (Webb, Theorem 9.6.1, p. 161;
Martínez, Corollary 2.9, p. 15). By `TauCeti.IsBlockIdempotent.nonempty_equiv_of_isDefectGroup_bot`
that character is then the only one in the block. -/
theorem isDefectGroup_bot_iff_exists_ordProj_dvd [HenselianRing O (maximalIdeal O)]
    (hK : ∀ V : FDRep K G, Simple V → finrank K (V ⟶ V) = 1) (hb : IsBlockIdempotent b) :
    IsDefectGroup (ResidueField O) p
      (centerMapRingHom G (residue O) b : MonoidAlgebra (ResidueField O) G) ⊥ ↔
        ∃ (n : ℕ) (χ : Representation K G (Fin n → K)), χ.IsIrreducible ∧
          χ.asAlgebraHom (centerMapRingHom G (algebraMap O K) b) ≠ 0 ∧
            ordProj[p] (Nat.card G) ∣ n := by
  constructor
  · intro hD
    obtain ⟨n, χ, hχ, hbχ⟩ := exists_isIrreducible_asAlgebraHom_ne_zero
      (hb.isIdempotentElem.map (centerMapRingHom G (algebraMap O K)) |>.map (Subalgebra.val _))
      (by
        intro h0
        refine hb.ne_zero (Subtype.ext (mapRingHom_injective
          (IsFractionRing.injective O K) ?_))
        simpa using h0)
    refine ⟨n, χ, hχ, hbχ, ?_⟩
    simpa using (hb.isDefectGroup_bot_iff_ordProj_dvd_finrank_of_isAbsolutelyIrreducible
      (hχ.isAbsolutelyIrreducible_of_scalarSchur hK) hbχ).1 hD
  · rintro ⟨n, χ, hχ, hbχ, h⟩
    exact (hb.isDefectGroup_bot_iff_ordProj_dvd_finrank_of_isAbsolutelyIrreducible
      (hχ.isAbsolutelyIrreducible_of_scalarSchur hK) hbχ).2 (by simpa using h)

end IsBlockIdempotent

end Ordinary

end TauCeti
