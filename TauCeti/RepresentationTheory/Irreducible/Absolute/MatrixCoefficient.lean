/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.RepresentationTheory.Irreducible.Absolute.Independence
public import Mathlib.RepresentationTheory.Character
import Mathlib.LinearAlgebra.BilinearForm.Properties
import TauCeti.LinearAlgebra.Trace.Nondegenerate
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Matrix coefficients of absolutely irreducible representations and squared dimensions

Let `ρ_1, …, ρ_r` be pairwise inequivalent absolutely irreducible representations of a monoid `G`
over a field `k`, on spaces `V_i`. A *matrix coefficient* of `ρ_i` is a function
`g ↦ φ (ρ_i g)` on `G`, for a linear form `φ` on `End_k(V_i)`; the functions
`g ↦ ℓ (ρ_i g v)` for `ℓ ∈ V_i*` and `v ∈ V_i` are the special case `φ = ℓ ∘ ev_v`, and span the
same space. The monoid algebra maps onto `∏ i, End_k(V_i)`
(`Representation.exists_forall_asAlgebraHom_eq_of_isAbsolutelyIrreducible`), so dually the matrix
coefficients of the different `ρ_i` are linearly independent:
a family of linear forms `φ_i` with `∑ i, φ_i (ρ_i g) = 0` for every `g` is zero. The space of
matrix coefficients is therefore a copy of `⨁ i, End_k(V_i)*`, of dimension `∑ i, (dim V_i)²`,
inside every space of functions on `G` containing them. It suffices for that space to contain
the right translates of the characters: the perfect trace pairing on each endomorphism algebra
and the surjective monoid-algebra action recover all matrix coefficients from those translates.

Two counts follow, in any characteristic and without assuming `k` algebraically closed.

* For a finite monoid, `∑ i, (dim V_i)² ≤ |G|`; over an algebraically closed field of
  characteristic prime to `|G|` the complete family of irreducible representations of a finite
  group gives equality (compare `AlgEquiv.sum_sq_eq_card_of_pi_matrix`).
* For a subgroup `N` of finite index in a group `G` acting trivially on every `V_i`, the matrix
  coefficients are invariant under right translation by `N`, so they are functions on `G ⧸ N` and
  `∑ i, (dim V_i)² ≤ [G : N]`. In particular a family of pairwise inequivalent absolutely
  irreducible representations trivial on `N` is finite.

These are the two estimates on the sum `d(n) = ∑ i, (dim V_i^{H_n})²` in the capture criterion of
Emerton and Paškūnas for a compact `p`-adic analytic group `H` with open normal subgroups `H_n`.
An irreducible representation `V_i` of `H` with `V_i^{H_n} ≠ 0` is trivial on the normal subgroup
`H_n`, so `d(n) ≤ [H : H_n]`; and a space of functions on `H` that contains the matrix coefficients
of these `V_i` has dimension at least `d(n)`.

## Main results

* `Representation.eq_zero_of_forall_sum_apply_eq_zero_of_isAbsolutelyIrreducible`: matrix
  coefficients of pairwise inequivalent absolutely irreducible representations are linearly
  independent.
* `Representation.sum_finrank_sq_le_finrank_of_isAbsolutelyIrreducible`: a finite-dimensional
  space of functions containing all right translates `g ↦ χ_i (g * a)` of their characters has
  dimension at least `∑ i, (dim V_i)²`.
* `Representation.sum_finrank_sq_le_natCard_of_isAbsolutelyIrreducible`: for a finite monoid,
  `∑ i, (dim V_i)² ≤ |G|`.
* `Representation.sum_finrank_sq_le_index_of_isAbsolutelyIrreducible`: for representations trivial
  on a subgroup `N` of finite index, `∑ i, (dim V_i)² ≤ [G : N]`.
* `Representation.finite_of_forall_apply_eq_one_of_isAbsolutelyIrreducible`: a family of pairwise
  inequivalent absolutely irreducible representations trivial on a subgroup of finite index is
  finite.

## References

* M. Emerton and V. Paškūnas, *On the density of supercuspidal points of fixed regular weight in
  local deformation rings and global Hecke algebras*, J. Éc. polytech. Math. **7** (2020),
  337–371, proof of Proposition 2.23.
* C. W. Curtis and I. Reiner, *Representation Theory of Finite Groups and Associative Algebras*,
  Interscience (1962), §27, Burnside's theorem and its consequences.
-/

public section

open Module

namespace Representation

variable {k G : Type*} [Field k] {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module k (V i)]

section Monoid

variable [Monoid G]

open scoped MonoidAlgebra in
/-- **Matrix coefficients of absolutely irreducible representations are linearly independent.**
Let `ρ i` be finitely many pairwise inequivalent absolutely irreducible representations of a monoid
over any field. If linear forms `φ i` on `End_k(V i)` satisfy `∑ i, φ i (ρ i g) = 0` for every
`g`, then every `φ i` is zero. -/
theorem eq_zero_of_forall_sum_apply_eq_zero_of_isAbsolutelyIrreducible [Fintype ι]
    (ρ : ∀ i, Representation k G (V i)) (hρ : ∀ i, (ρ i).IsAbsolutelyIrreducible)
    (h : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    {φ : ∀ i, Module.Dual k (Module.End k (V i))} (hφ : ∀ g, ∑ i, φ i (ρ i g) = 0) :
    φ = 0 := by
  classical
  -- The relation extends linearly from `G` to the monoid algebra.
  have hA (a : k[G]) : ∑ i, φ i ((ρ i).asAlgebraHom a) = 0 := by
    induction a using MonoidAlgebra.induction_on with
    | of g => simpa [asAlgebraHom_of] using hφ g
    | add a b ha hb => simp only [map_add, Finset.sum_add_distrib, ha, hb, add_zero]
    | smul r a ha => simp only [map_smul, smul_eq_mul, ← Finset.mul_sum, ha, mul_zero]
  -- The monoid algebra acts on the `j`-th representation by any given endomorphism and on the
  -- others by zero.
  funext j
  refine LinearMap.ext fun f ↦ ?_
  obtain ⟨a, ha⟩ :=
    exists_forall_asAlgebraHom_eq_of_isAbsolutelyIrreducible ρ hρ h (Pi.single j f)
  rw [Pi.zero_apply, LinearMap.zero_apply, ← hA a, Finset.sum_eq_single j
    (fun i _ hij ↦ by rw [ha, Pi.single_eq_of_ne hij, map_zero]) (by simp), ha, Pi.single_eq_same]

/-- A subspace of functions on the monoid that contains every right translate of the character
of an absolutely irreducible representation contains every one of its matrix coefficients. -/
theorem forall_dual_apply_mem_of_character_mul_mem {E : Type*} [AddCommGroup E] [Module k E]
    (ρ : Representation k G E) (hρ : ρ.IsAbsolutelyIrreducible)
    (U : Submodule k (G → k)) (hU : ∀ a, (fun g ↦ ρ.character (g * a)) ∈ U)
    (φ : Module.Dual k (Module.End k E)) : (fun g ↦ φ (ρ g)) ∈ U := by
  have : FiniteDimensional k E := hρ.finiteDimensional
  let B := (LinearMap.mul k (Module.End k E)).compr₂ (LinearMap.trace k E)
  have hB : B.Nondegenerate := LinearMap.nondegenerate_mul_compr₂_trace
  obtain ⟨T, rfl⟩ := (LinearMap.BilinForm.toDual B hB).surjective φ
  obtain ⟨a, rfl⟩ := hρ.asAlgebraHom_surjective T
  have ha (a : MonoidAlgebra k G) :
      (fun g ↦ LinearMap.trace k E (ρ g * ρ.asAlgebraHom a)) ∈ U := by
    induction a using MonoidAlgebra.induction_linear with
    | zero =>
        convert U.zero_mem using 1
        funext g
        simp only [map_zero, mul_zero, Pi.zero_apply]
    | add a b ha hb =>
        simpa [mul_add, Pi.add_def] using U.add_mem ha hb
    | single a r =>
        simpa [asAlgebraHom_single, mul_smul_comm, ← map_mul, character, Pi.smul_def]
          using U.smul_mem r (hU a)
  simpa only [LinearMap.BilinForm.toDual_def, B, LinearMap.compr₂_apply, LinearMap.mul_apply',
    LinearMap.trace_mul_comm] using ha a

/-- **A space of functions containing the character translates has dimension at least
`∑ i, (dim V i)²`.** Let `ρ i` be finitely many pairwise inequivalent absolutely irreducible
representations of a monoid over any field. A finite-dimensional space `W` of functions on the
monoid containing every right translate `g ↦ (ρ i).character (g * a)` has dimension at least
`∑ i, (dim V i)²`. -/
theorem sum_finrank_sq_le_finrank_of_isAbsolutelyIrreducible [Fintype ι]
    (ρ : ∀ i, Representation k G (V i)) (hρ : ∀ i, (ρ i).IsAbsolutelyIrreducible)
    (h : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j))) (W : Submodule k (G → k))
    [FiniteDimensional k W]
    (hW : ∀ i a, (fun g ↦ (ρ i).character (g * a)) ∈ W) :
    ∑ i, finrank k (V i) ^ 2 ≤ finrank k W := by
  have (i : ι) : FiniteDimensional k (V i) := (hρ i).finiteDimensional
  have hcoeff (i : ι) (φ : Module.Dual k (Module.End k (V i))) :
      (fun g ↦ φ (ρ i g)) ∈ W :=
    forall_dual_apply_mem_of_character_mul_mem (ρ i) (hρ i) W (hW i) φ
  -- The matrix coefficient map `(φ i) ↦ (g ↦ ∑ i, φ i (ρ i g))` into `W` is injective.
  let c : (∀ i, Module.Dual k (Module.End k (V i))) →ₗ[k] W :=
    { toFun φ := ⟨fun g ↦ ∑ i, φ i (ρ i g), by
        simpa only [Finset.sum_fn] using W.sum_mem fun i _ ↦ hcoeff i (φ i)⟩
      map_add' φ ψ := by ext; simp [Finset.sum_add_distrib]
      map_smul' r φ := by ext; simp [Finset.mul_sum] }
  have hc : Function.Injective c := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    refine fun φ hφ ↦ eq_zero_of_forall_sum_apply_eq_zero_of_isAbsolutelyIrreducible ρ hρ h
      fun g ↦ ?_
    simpa [c] using congr_arg (fun w : W ↦ (w : G → k) g) hφ
  calc ∑ i, finrank k (V i) ^ 2
      = finrank k (∀ i, Module.Dual k (Module.End k (V i))) := by
        simp [Module.finrank_pi_fintype, Subspace.dual_finrank_eq, Module.finrank_linearMap, sq]
    _ ≤ finrank k W := LinearMap.finrank_le_finrank_of_injective hc

/-- **The squared dimensions of absolutely irreducible representations of a finite monoid sum to
at most its order.** For finitely many pairwise inequivalent absolutely irreducible representations
`ρ i` of a finite monoid `G` over any field, `∑ i, (dim V i)² ≤ |G|`. -/
theorem sum_finrank_sq_le_natCard_of_isAbsolutelyIrreducible [Finite G] [Fintype ι]
    (ρ : ∀ i, Representation k G (V i)) (hρ : ∀ i, (ρ i).IsAbsolutelyIrreducible)
    (h : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j))) :
    ∑ i, finrank k (V i) ^ 2 ≤ Nat.card G := by
  have := Fintype.ofFinite G
  calc ∑ i, finrank k (V i) ^ 2 ≤ finrank k (⊤ : Submodule k (G → k)) :=
        sum_finrank_sq_le_finrank_of_isAbsolutelyIrreducible ρ hρ h ⊤ fun _ _ ↦
          Submodule.mem_top
    _ = Nat.card G := by
        rw [finrank_top, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

end Monoid

section Group

variable [Group G]

/-- **Squared dimensions and the index of a common kernel.** Let `ρ i` be finitely many pairwise
inequivalent absolutely irreducible representations of a group `G` over any field, all trivial on a
subgroup `N` of finite index. Then `∑ i, (dim V i)² ≤ [G : N]`: the matrix coefficients are
functions on `G ⧸ N`. -/
theorem sum_finrank_sq_le_index_of_isAbsolutelyIrreducible [Fintype ι]
    (ρ : ∀ i, Representation k G (V i)) (hρ : ∀ i, (ρ i).IsAbsolutelyIrreducible)
    (h : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j))) (N : Subgroup G) [N.FiniteIndex]
    (hN : ∀ i, ∀ n ∈ N, ρ i n = 1) :
    ∑ i, finrank k (V i) ^ 2 ≤ N.index := by
  have := Fintype.ofFinite (G ⧸ N)
  -- The functions on `G` pulled back from `G ⧸ N`.
  let W := LinearMap.range (LinearMap.funLeft k k (QuotientGroup.mk : G → G ⧸ N))
  calc ∑ i, finrank k (V i) ^ 2 ≤ finrank k W := by
        refine sum_finrank_sq_le_finrank_of_isAbsolutelyIrreducible ρ hρ h W fun i a ↦
          ⟨fun q ↦ (ρ i).character (q.out * a), ?_⟩
        funext g
        obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N g
        simp [character, hn, hN i n n.property, map_mul]
    _ ≤ finrank k (G ⧸ N → k) := LinearMap.finrank_range_le _
    _ = N.index := by
        rw [Module.finrank_fintype_fun_eq_card, Subgroup.index_eq_card, Nat.card_eq_fintype_card]

/-- **Finiteness of absolutely irreducible representations trivial on a subgroup of finite
index.** A family of pairwise inequivalent absolutely irreducible representations `ρ i` of a group
over any field, all trivial on a common subgroup of finite index, is finite. -/
theorem finite_of_forall_apply_eq_one_of_isAbsolutelyIrreducible
    (ρ : ∀ i, Representation k G (V i)) (hρ : ∀ i, (ρ i).IsAbsolutelyIrreducible)
    (h : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j))) (N : Subgroup G) [N.FiniteIndex]
    (hN : ∀ i, ∀ n ∈ N, ρ i n = 1) :
    Finite ι := by
  by_contra hι
  rw [not_finite_iff_infinite] at hι
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ι (N.index + 1)
  -- The subfamily indexed by `s` has `N.index + 1` members, each of dimension at least one.
  have hsum := sum_finrank_sq_le_index_of_isAbsolutelyIrreducible (fun i : s ↦ ρ i)
    (fun i ↦ hρ i) (fun i j hij ↦ h (Subtype.coe_injective.ne hij)) N fun i ↦ hN i
  have hle : s.card ≤ ∑ i : s, finrank k (V i) ^ 2 :=
    calc s.card = ∑ _i : s, 1 := by simp
      _ ≤ ∑ i : s, finrank k (V i) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Nat.one_le_pow _ _ (hρ i).finrank_pos
  omega

end Group

end Representation
