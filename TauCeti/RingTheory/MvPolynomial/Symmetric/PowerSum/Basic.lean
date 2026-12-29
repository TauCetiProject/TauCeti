/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.GroupTheory.GroupAction.DomAct.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.GroupTheory.Perm.Basic
public import TauCeti.GroupTheory.Perm.FiberSubgroup
public import TauCeti.GroupTheory.Perm.SumCongr
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous
import TauCeti.Algebra.MvPolynomial.Monomial
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.GroupTheory.GroupAction.Burnside
import TauCeti.GroupTheory.GroupAction.DomAct
import TauCeti.GroupTheory.Perm.Partition

/-!
# Power sums over the cycle type of a permutation

Let `π` be a permutation of a finite set `α`, with cycle lengths `ρ₁, ρ₂, …` (fixed points
counted as cycles of length one), and let `p_ρ = ∏ᵢ p_{ρᵢ}` be the corresponding product of power
sums in the variables `x_i`, `i ∈ σ`.  Expanding the product chooses one variable for each cycle
of `π`, that is, a colouring `f : α → σ` constant on the cycles of `π`:

`p_ρ = ∑_{f : α → σ, f ∘ π = f} ∏_{a ∈ α} x_{f a}`.

So the coefficient of `x^d` in `p_ρ` is the number of `π`-invariant colourings of `α` using each
colour `i` exactly `d i` times.  This is the combinatorial half of the Frobenius formula for the
permutation characters of the symmetric group: an invariant colouring with prescribed colour
multiplicities is a tabloid fixed by `π`, so these coefficients are the values of the permutation
characters of the Young permutation modules.

Summing over the elements of a finite group `G` acting on `α` counts each colouring once for each
element of its stabilizer. The stabilizers of the colourings in one orbit have orders summing to
`|G|`, so the sum is `|G|` times the sum of one monomial for each orbit: this is the polynomial
identity behind Pólya's enumeration theorem.

## Main results

* `TauCeti.pderiv_psum`: the partial derivative of a power sum is a power of a single
  variable multiplied by the degree.

* `TauCeti.psumPart_isSymmetric` and `TauCeti.isHomogeneous_psumPart`: a product of power sums
  over a partition of `n` is symmetric and homogeneous of degree `n`, that is, it lies in
  `TauCeti.symmetricHomogeneousSubmodule` (`TauCeti.psumPart_mem_symmetricHomogeneousSubmodule`).
* `TauCeti.psumPart_partition_sumCongr` and `TauCeti.psumPart_partition_finSumPerm`: the
  power-sum product of a sum or block permutation is the product of the power-sum products of its
  two blocks; `TauCeti.psumPart_partition_permCongr`: it is invariant under transport along an
  equivalence.
* `TauCeti.psumPart_partition_eq_sum_prod_X`: **the power-sum product over the cycle type of `π`
  is the generating function of the `π`-invariant colourings.**
* `TauCeti.coeff_psumPart_partition`: its coefficient at `x^d` counts the `π`-invariant colourings
  with `d i` points of each colour `i`.
* `TauCeti.sum_psumPart_partition_eq_natCard_nsmul_sum_quotient`: summed over a finite
  group `G` acting on `α`, the power-sum products give `|G|` times the sum of the monomials
  `∏_a x_{f a}` of one colouring `f` in each `G`-orbit.
* `TauCeti.sum_card_smul_psumPart_partition`: **averaged over `Equiv.Perm α` against the number of
  invariant colourings with fiber sizes `r`, the power-sum products give `(card α)! • ∏ᵢ h_{r i}`.**

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 7.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Proposition 7.7.1 and Section 7.18.
-/

public section

namespace TauCeti

open Equiv Equiv.Perm Finset MvPolynomial

variable {σ : Type*} (R : Type*) [CommSemiring R]

/-- **A product of power sums is a symmetric polynomial**, each factor being symmetric. -/
theorem psumPart_isSymmetric [Fintype σ] {n : ℕ} (μ : n.Partition) :
    (psumPart σ R μ).IsSymmetric := by
  rw [psumPart]
  refine Multiset.prod_induction _ _ (fun _ _ => IsSymmetric.mul) IsSymmetric.one fun p hp => ?_
  obtain ⟨k, -, rfl⟩ := Multiset.mem_map.mp hp
  exact psum_isSymmetric σ R k

/-- The power sum `p_k = ∑ᵢ xᵢ ^ k` is homogeneous of degree `k`. -/
theorem isHomogeneous_psum [Fintype σ] (k : ℕ) : (psum σ R k).IsHomogeneous k :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i k

/-- The `i`-th partial derivative of the degree-`n` power sum is `n * X i ^ (n - 1)`. -/
@[simp]
theorem pderiv_psum [Fintype σ] (i : σ) (n : ℕ) :
    pderiv i (psum σ R n) = (n : MvPolynomial σ R) * X i ^ (n - 1) := by
  classical
  rw [psum, map_sum, Finset.sum_eq_single i]
  · simp only [pderiv_pow, pderiv_X_self, mul_one]
  · intro j _ hji
    rw [pderiv_pow, pderiv_X_of_ne hji, mul_zero]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

variable {R} in
/-- **Stability of the power sums of positive degree**: setting the last of `d + 1` variables to
zero turns `p_n` in `d + 1` variables into `p_n` in `d` variables. For `n = 0` this fails, as the
zeroth power sum counts the variables.

Not a `simp` lemma: `simp` rewrites `aeval` to `bind₁` by `MvPolynomial.aeval_eq_bind₁`, so this
left-hand side is not in `simp`-normal form. -/
theorem aeval_snoc_zero_psum (d : ℕ) {n : ℕ} (hn : n ≠ 0) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) (psum (Fin (d + 1)) R n) =
      psum (Fin d) R n := by
  simp [psum, map_sum, Fin.sum_univ_castSucc, hn]

/-- **A product of power sums is homogeneous**, of degree the number its partition partitions. -/
theorem isHomogeneous_psumPart [Fintype σ] {n : ℕ} (μ : n.Partition) :
    (psumPart σ R μ).IsHomogeneous n := by
  rw [psumPart]
  have h := (mem_symmetricHomogeneousSubmodule.mp
    (μ.parts.prod_map_mem_symmetricHomogeneousSubmodule id (psum σ R)
      fun k _ => mem_symmetricHomogeneousSubmodule.mpr
        ⟨psum_isSymmetric σ R k, isHomogeneous_psum R k⟩)).2
  simpa only [Multiset.map_id, μ.parts_sum] using h

/-- **A product of power sums is symmetric and homogeneous**, of degree the number its partition
partitions. -/
theorem psumPart_mem_symmetricHomogeneousSubmodule [Fintype σ] {n : ℕ} (μ : n.Partition) :
    psumPart σ R μ ∈ symmetricHomogeneousSubmodule σ R n :=
  mem_symmetricHomogeneousSubmodule.mpr ⟨psumPart_isSymmetric R μ, isHomogeneous_psumPart R μ⟩

/-- The power-sum product of the cycle type of a sum permutation is the product of the power-sum
products of the cycle types of its two summands. -/
@[simp]
theorem psumPart_partition_sumCongr [Fintype σ] {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (a : Perm α) (b : Perm β) :
    psumPart σ R (Perm.sumCongr a b).partition =
      psumPart σ R a.partition * psumPart σ R b.partition := by
  simp only [psumPart, parts_partition_sumCongr, Multiset.map_add, Multiset.prod_add]

/-- Transporting a permutation along an equivalence does not change the power-sum product of its
cycle type. -/
@[simp]
theorem psumPart_partition_permCongr [Fintype σ] {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (a : Perm α) :
    psumPart σ R (e.permCongr a).partition = psumPart σ R a.partition := by
  simp only [psumPart, parts_partition_permCongr]

/-- The power-sum product of the cycle type of a block permutation is the product of the
power-sum products of the cycle types of its two blocks. -/
@[simp]
theorem psumPart_partition_finSumPerm [Fintype σ] {m n : ℕ} (a : Perm (Fin m))
    (b : Perm (Fin n)) :
    psumPart σ R (finSumPerm a b).partition =
      psumPart σ R a.partition * psumPart σ R b.partition := by
  simp only [psumPart, parts_partition_finSumPerm, Multiset.map_add, Multiset.prod_add]

variable {α : Type*}

variable [Fintype α] [DecidableEq α] [Fintype σ]

section InvariantColouring

/-- Local decidable equality for colourings in the power-sum expansion. -/
noncomputable local instance instDecidableEqPowerSumColour : DecidableEq σ := Classical.decEq σ

/-- **The power-sum product over the cycle type of `π` is the generating function of the
`π`-invariant colourings**: `p_ρ = ∑_{f ∘ π = f} ∏_a x_{f a}`, where `ρ` is the cycle type of `π`
with its fixed points counted as parts equal to one. -/
theorem psumPart_partition_eq_sum_prod_X (π : Perm α) :
    psumPart σ R π.partition =
      ∑ f ∈ univ.filter fun f : α → σ => f ∘ π = f, ∏ a, X (f a) := by
  let m : α → Quotient (SameCycle.setoid π) := Quotient.mk _
  -- `TauCeti.fullCycleType_eq_map_card_filter` is stated with classical decidability; working with
  -- the same instance on the cycles keeps its fibre cardinalities literally the ones below.
  let _ : DecidableEq (Quotient (SameCycle.setoid π)) := fun a b => Classical.propDecidable (a = b)
  let _ : Fintype (Quotient (SameCycle.setoid π)) := Fintype.ofFinite _
  -- The parts of the cycle type are the sizes of the cycles, that is, of the fibres of `m`.
  have hparts : π.partition.parts =
      (univ : Finset (Quotient (SameCycle.setoid π))).val.map
        fun c => Fintype.card {a // m a = c} := by
    rw [← fullCycleType_def, fullCycleType_eq_map_card_filter π m
        fun x y => (@Quotient.eq _ (SameCycle.setoid π) x y).symm,
      image_univ_of_surjective Quotient.mk_surjective]
    exact Multiset.map_congr rfl fun c _ => (Fintype.card_subtype _).symm
  -- Expanding the product of power sums chooses one colour for each cycle.
  rw [psumPart, hparts, Multiset.map_map, ← Finset.prod_eq_multiset_prod]
  simp only [Function.comp_apply, psum]
  rw [Fintype.prod_sum, Finset.sum_subtype (univ.filter fun f : α → σ => f ∘ π = f)
    (p := fun f => f ∘ π = f) fun f => by rw [mem_filter, and_iff_right (mem_univ f)]]
  refine Fintype.sum_equiv (invariantColouringEquiv π) _ _ fun g => ?_
  simp only [invariantColouringEquiv_apply_coe]
  rw [← Fintype.prod_fiberwise' m fun c => X (g c)]
  exact Finset.prod_congr rfl fun c _ => by rw [Finset.prod_const, Finset.card_univ]

/-- **The coefficients of the power-sum product over the cycle type of `π` count invariant
colourings**: the coefficient of `x^d` is the number of colourings `f : α → σ` fixed by `π` that
use each colour `i` exactly `d i` times. -/
theorem coeff_psumPart_partition (π : Perm α) (d : σ →₀ ℕ) :
    (psumPart σ R π.partition).coeff d =
      #{f : α → σ | f ∘ π = f ∧ ∀ i, #{a | f a = i} = d i} := by
  classical
  have hX : ∀ f : α → σ, ∏ a, (X (f a) : MvPolynomial σ R) =
      monomial (Multiset.toFinsupp (univ.val.map f)) 1 := fun f => by
    rw [← prod_map_X_eq_monomial, Multiset.map_map]
    rfl
  have hcontent : ∀ f : α → σ,
      d = Multiset.toFinsupp (univ.val.map f) ↔ ∀ i, #{a | f a = i} = d i := fun f => by
    rw [eq_comm, Finsupp.ext_iff]
    refine forall_congr' fun i => ?_
    rw [Multiset.toFinsupp_apply, Multiset.count_map, Finset.card_def, Finset.filter_val]
    simp only [eq_comm]
  rw [psumPart_partition_eq_sum_prod_X, coeff_sum]
  simp only [hX, coeff_monomial, sum_boole, filter_filter, hcontent]

/-- **Burnside's lemma for the power sums of a group action.** Let a finite group `G` act on `α`,
not necessarily faithfully, and so on the colourings `f : α → σ` by precomposition. The sum over
`g ∈ G` of the power-sum products over the cycle type `ρ(g)` of the permutation of `α` induced by
`g` is `|G|` times the sum, over the orbits, of the monomial `∏_a x_{f a}` of one colouring `f` in
each orbit:

`∑_{g ∈ G} p_{ρ(g)} = |G| • ∑_{orbits} ∏_a x_{f a}`. -/
theorem sum_psumPart_partition_eq_natCard_nsmul_sum_quotient (G : Type*) [Group G]
    [_root_.MulAction G α] [Fintype G]
    [Fintype (_root_.MulAction.orbitRel.Quotient Gᵈᵐᵃ (α → σ))] :
    ∑ g : G, psumPart σ R (_root_.MulAction.toPerm g : Perm α).partition =
      Nat.card G • ∑ ω : _root_.MulAction.orbitRel.Quotient Gᵈᵐᵃ (α → σ),
        ∏ a, (X (ω.out a) : MvPolynomial σ R) := by
  classical
  have := Fintype.ofEquiv G (DomMulAct.mk (M := G))
  have hX (c : Gᵈᵐᵃ) (f : α → σ) : ∏ a, (X ((c • f) a) : MvPolynomial σ R) = ∏ a, X (f a) :=
    DomMulAct.prod_smul_apply c f X
  rw [← Nat.card_congr (DomMulAct.mk (M := G)).symm,
    ← sum_sum_fixedBy_eq_natCard_nsmul_sum_quotient (fun f : α → σ => ∏ a, (X (f a) :
      MvPolynomial σ R)) hX,
    ← (DomMulAct.mk (M := G)).sum_comp]
  refine sum_congr rfl fun g _ => ?_
  rw [psumPart_partition_eq_sum_prod_X]
  -- A colouring is fixed by `g` exactly when it is constant along `g`.
  refine sum_congr (Finset.ext fun f => ?_) fun _ _ => rfl
  simp [funext_iff, DomMulAct.smul_apply]

end InvariantColouring

/-! ### Averaging over the symmetric group -/

section Average

variable [DecidableEq σ] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A pair of colourings, one fixed by `π` with fibers of sizes `r` and one fixed by `π`, is a
colouring by pairs fixed by `π` whose first coordinate has fibers of sizes `r`: the permutation
character count times the power-sum product is a sum over such colourings by pairs. -/
private theorem card_filter_smul_psumPart_eq_sum_ite (r : ι → ℕ) (π : Perm α) :
    #{c : α → ι | c ∘ π = c ∧ ∀ i, #{a | c a = i} = r i} • psumPart σ R π.partition =
      ∑ h : α → ι × σ, if h ∘ π = h ∧ ∀ i, #{a | (h a).1 = i} = r i
        then ∏ a, (X (h a).2 : MvPolynomial σ R) else 0 := by
  rw [psumPart_partition_eq_sum_prod_X, ← sum_const, ← sum_product', ← sum_filter]
  refine sum_equiv (arrowProdEquivProdArrow α (fun _ => ι) (fun _ => σ)).symm (fun x => ?_)
    fun x _ => rfl
  simp only [mem_product, mem_filter, mem_univ, true_and, funext_iff, Function.comp_apply,
    arrowProdEquivProdArrow, coe_fn_symm_mk, Prod.ext_iff, forall_and]
  tauto

/-- For a colouring `h` of `α` by pairs, the sum over the permutations preserving `h` and the
first coordinate fiber sizes `r` of the monomial of `h` is the size of the stabiliser of `h` times
the term `F` of the fiber sizes of `h`. -/
private theorem sum_ite_prod_X_eq_natCard_smul (r : ι → ℕ) (F : (ι × σ → ℕ) → MvPolynomial σ R)
    (hF : F = fun A => if ∀ i, ∑ s, A (i, s) = r i then ∏ s, X s ^ ∑ i, A (i, s) else 0)
    (h : α → ι × σ) :
    (∑ π : Perm α, if h ∘ π = h ∧ ∀ i, #{a | (h a).1 = i} = r i
      then ∏ a, (X (h a).2 : MvPolynomial σ R) else 0) =
      Nat.card (fiberSubgroup h) • F fun k => #{a | h a = k} := by
  subst hF
  have hcard : Nat.card (fiberSubgroup h) = #{π : Perm α | h ∘ π = h} := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun π => by
      rw [mem_fiberSubgroup, funext_iff]; rfl)
  -- the fibers of the two coordinates of `h` are unions of fibers of `h`
  have hfst : ∀ i, #{a | (h a).1 = i} = ∑ s, #{a | h a = (i, s)} := fun i => by
    rw [card_eq_sum_card_fiberwise (f := fun a => (h a).2) (t := univ) fun _ _ => mem_univ _]
    exact sum_congr rfl fun s _ => by
      rw [filter_filter]
      exact congrArg card (filter_congr fun a _ => by simp [Prod.ext_iff])
  have hsnd : ∀ s, #{a | (h a).2 = s} = ∑ i, #{a | h a = (i, s)} := fun s => by
    rw [card_eq_sum_card_fiberwise (f := fun a => (h a).1) (t := univ) fun _ _ => mem_univ _]
    exact sum_congr rfl fun i _ => by
      rw [filter_filter]
      exact congrArg card (filter_congr fun a _ => by simp [Prod.ext_iff, and_comm])
  have hX : ∏ a, (X (h a).2 : MvPolynomial σ R) = ∏ s, X s ^ #{a | (h a).2 = s} := by
    rw [← prod_fiberwise' univ (fun a => (h a).2) fun s => (X s : MvPolynomial σ R)]
    simp only [prod_const]
  simp only [← hfst, ← hsnd, ← hX, hcard]
  split_ifs with hC
  · simp only [hC, implies_true, and_true]
    rw [← sum_filter, sum_const]
  · simp [hC]

/-- **Averaging power sums against invariant colourings gives complete homogeneous polynomials**:
for `r : ι → ℕ` with total `card α`,

`∑_π #{c : α → ι | c ∘ π = c, c has fibers of sizes r} • p_{ρ(π)} = (card α)! • ∏ᵢ h_{r i}`.

The count on the left is the value at `π` of the permutation character on the colourings with
fiber sizes `r`, so this is the statement that the Frobenius characteristic of that permutation
representation is the product `∏ᵢ h_{r i}`.  Both sides expand over colourings of `α` by pairs
`ι × σ`: the left side counts each pair colouring once for every permutation preserving it, and
`TauCeti.sum_natCard_fiberSubgroup_smul` evaluates that count. -/
theorem sum_card_smul_psumPart_partition (r : ι → ℕ) (hr : ∑ i, r i = Fintype.card α) :
    ∑ π : Perm α, #{c : α → ι | c ∘ π = c ∧ ∀ i, #{a | c a = i} = r i} •
        psumPart σ R π.partition =
      (Fintype.card α).factorial • ∏ i, hsymm σ R (r i) := by
  -- the term of a colouring by pairs, read off its fiber sizes `A : ι × σ → ℕ`
  let F : (ι × σ → ℕ) → MvPolynomial σ R := fun A =>
    if ∀ i, ∑ s, A (i, s) = r i then ∏ s, X s ^ ∑ i, A (i, s) else 0
  have h2 := fun h : α → ι × σ => sum_ite_prod_X_eq_natCard_smul (R := R) r F rfl h
  rw [sum_congr rfl fun π _ => card_filter_smul_psumPart_eq_sum_ite R r π, sum_comm,
    sum_congr rfl fun h _ => h2 h, sum_natCard_fiberSubgroup_smul]
  congr 1
  -- a fiber-size function with the right row sums is a family of exponent vectors, one per row
  simp only [F]
  rw [← sum_filter]
  simp_rw [hsymm_eq_sum_piAntidiag]
  rw [prod_univ_sum]
  refine sum_nbij' (fun A i s => A (i, s)) (fun D p => D p.1 p.2) (fun A hA => ?_)
    (fun D hD => ?_) (fun _ _ => rfl) (fun _ _ => rfl) (fun A _ => ?_)
  · rw [mem_filter] at hA
    simp only [Fintype.mem_piFinset, mem_piAntidiag, mem_univ, implies_true, and_true]
    exact hA.2
  · simp only [Fintype.mem_piFinset, mem_piAntidiag, mem_univ, implies_true, and_true] at hD
    simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true, hD]
    rw [Fintype.sum_prod_type]
    simp only [hD, hr]
  · rw [prod_comm]
    exact prod_congr rfl fun s _ => (prod_pow_eq_pow_sum _ _ _).symm

end Average

end TauCeti
