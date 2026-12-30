/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.Basic
public import TauCeti.RingTheory.DiscreteValuationRing.KernelLength
import TauCeti.LinearAlgebra.Matrix.Module

/-!
# Selmer modules of all specialisations as kernels of one matrix

Let `G` be a topological group, `N` an open normal subgroup of finite index, `Λ` a commutative
ring, `a ∈ Λ`, and `ρ : G → Mₙ(Λ)` a map that is constant modulo `a` along the cosets of `N`:
`a ∣ ρ(gm) - ρ(g)` entrywise for `m ∈ N`. Let `X ⊆ G` and let `L` be a set of relations
`G →₀ Mₙ(Λ)`. For a ring homomorphism `ev : Λ → O` put `B = O/(ev a)`, and consider the Selmer
module (`TauCeti.cocycleSelmerModule`) of the locally constant cocycles `c : G → Bⁿ` for
`g ↦ ev(ρ(g))` that vanish on `X ∪ N` and obey the relations `ev(L)`.

Such a cocycle is constant on the cosets of `N`, since `c(gm) = c(g) + ρ(g) c(m) = c(g)`, so it is
a function on the finite set `G ⧸ N`, and the cocycle identity, the vanishing conditions and the
relations become linear equations in its values whose coefficients are the images under `ev` of
entries of the `ρ(g)` and of the relations. These equations do not depend on `ev`: they are the
rows of one matrix `TauCeti.cocycleSelmerMatrix N ρ X L` over `Λ`, with columns indexed by the
finite set `(G ⧸ N) × n` and possibly infinitely many rows, and the Selmer module at `ev` is the
kernel of its image under `ev` acting on `B^((G ⧸ N) × n)`
(`TauCeti.cocycleSelmerModuleEquivKer`). Over a discrete valuation ring `O` with `ev a ≠ 0` the
length of the kernel is the least valuation of `ev(P)` for `P` among the maximal minors of the
matrix stacked on `a • 1` (`Matrix.isLeast_length_ker`), so one set of elements of `Λ` computes
the Selmer lengths at all specialisations at once (`TauCeti.isLeast_length_cocycleSelmerModule`),
and a minor attaining the length at one point bounds it at every other point
(`TauCeti.exists_mem_rowLatticeMinors_length_cocycleSelmerModule`).

The main example is the family of polynomial twists of a map `ρ : G → Mₙ(O)` by maps
`h_j : G → ℤ/q`, `j ∈ σ`: over `Λ = O[X_j : j ∈ σ]` the *polynomial twist*
`ψ_X(g) = ∏_j (1 + X_j)^(h_j(g))` (`TauCeti.polynomialTwist`, with `h_j(g)` read through
`ZMod.val`: in `[0, q)` for `q > 0`, and as the absolute value for `q = 0`) gives the matrix-valued
map `g ↦ ψ_X(g) ρ(g)` (`TauCeti.polynomialTwistMatrix`), whose specialisation at a point `x ∈ O'^σ`
over `e : O → O'` is the matrix-valued map `g ↦ ψ_x(g) e(ρ(g))`. When `q > 0`, the `h_j` are
homomorphisms and the `ζ_j` are `q`-th roots of unity, the specialisation at `x_j = ζ_j - 1` is
`g ↦ χ(g) e(ρ(g))` for the character `χ = ∏_j ζ_j^(h_j)`; if moreover `ρ` is a representation, this
is the twist of `e ∘ ρ` by `χ`. If the `h_j` are constant along the cosets of `N` and
`ρ ≡ ρ(g)` modulo `a` there, the Selmer lengths of all these specialisations at all points, over
every `e : O → O'` into a discrete valuation ring with `e(a) ≠ 0`, are least valuations of one set
of polynomials (`TauCeti.isLeast_length_cocycleSelmerModule_polynomialTwist`).

The vanishing on `N` is part of the conditions. For a topological group `G` with an open subgroup
`U` of finite index that has only finitely many continuous homomorphisms to `ℤ/m`, where `m ≠ 0`,
there is one open normal subgroup `N ≤ U` of `G` such that every continuous cocycle on `G` with
values in a discrete `G`-module killed by `m` on which `U` acts trivially restricts to zero on `N`
(`TauCeti.ContCohomology.exists_openNormalSubgroup_forall_mem_Z1`); for such an `N` and such
coefficients the vanishing condition on `N` is automatic.

## Main definitions

* `TauCeti.cocycleSelmerMatrix N ρ X L`: the matrix of the Selmer system.
* `TauCeti.polynomialTwist h g`: the polynomial `∏_j (1 + X_j)^(h_j(g))`.
* `TauCeti.polynomialTwistMatrix ρ h g`: the matrix `ψ_X(g) ρ(g)` over `O[X_j]`.

## Main results

* `TauCeti.mem_ker_map_cocycleSelmerMatrix_iff`: the equations of the system.
* `TauCeti.cocycleSelmerModuleEquivKer`: the Selmer module at `ev` is the kernel of the image of
  the matrix under `ev`.
* `TauCeti.isLeast_length_cocycleSelmerModule`: its length is the least valuation of a maximal
  minor.
* `TauCeti.exists_mem_rowLatticeMinors_length_cocycleSelmerModule`: a minor that computes the
  length at one point bounds the length at every point.
* `TauCeti.smul_polynomialTwist_mul_eq`: the specialised polynomial twist matrices at `g` and at
  `gm`, for `m ∈ N`, act on `(O'/(e(a)))ⁿ` in the same way.
* `TauCeti.length_cocycleSelmerModule_eval₂Hom_polynomialTwistMatrix`: specialising the
  polynomial twist matrix, its modulus and its relations gives the Selmer module of the twist.
* `TauCeti.isLeast_length_cocycleSelmerModule_polynomialTwist`: the statement for the polynomial
  twists of a matrix-valued map.

## Provenance

The presentation of the Selmer modules of all twists by one matrix over a polynomial ring, with
lengths read off from its maximal minors, follows `New.Selmer.exists_matrix_selmerAtPoint_equiv`,
`New.Selmer.exists_isLeast_length_selmerAtPoint` and `New.Selmer.exists_sharp_polynomial` in the
file `src/New/Congruences/Selmer/OneSystem.lean` of grh-lean (https://github.com/lsernau/grh-lean,
commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
which concern `Gal(Ω/E)`, a representation over the
ring of integers of a finite extension of `ℚ_ℓ` and its polynomial twists. **Adapted, not
copied**: here the matrix is built for any coefficient ring `Λ` and any map `ρ : G → Mₙ(Λ)`
constant modulo `a` along the cosets of an open normal subgroup of finite index, and the vanishing
on that subgroup is a condition of the Selmer module rather than a consequence of the arithmetic
of `G`.

## References

* B. Mazur and K. Rubin, *Organizing the arithmetic of elliptic curves*, Adv. Math. 198 (2005),
  504–546: Selmer modules presented by matrices.
* J. Nekovář, *Selmer complexes*, Astérisque 310 (2006), §6.1 and Theorem 7.8.6.
-/

public section

noncomputable section

open Function Module Submodule IsDiscreteValuationRing
open scoped Matrix.Module

namespace TauCeti

section System

variable {G : Type*} [Group G] {Λ : Type*} [CommRing Λ] {n : Type*} [Fintype n] [DecidableEq n]
  (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)] [DecidableEq (G ⧸ N)]

/-- **The matrix of the Selmer system.** Its columns are indexed by `(G ⧸ N) × n`, the coordinates
of a function `w : G ⧸ N → Bⁿ`, and its rows are the equations
* `w(ij)_p - w(i)_p - ∑_s ρ(gᵢ)_{ps} w(j)_s = 0` for `i, j ∈ G ⧸ N`, `p ∈ n`, with `gᵢ` the chosen
  representative of `i` (the cocycle identity);
* `w(g)_p = 0` for `g ∈ X` (vanishing on `X`);
* `∑_{g} ∑_s R(g)_{ps} w(g)_s = 0` for `R ∈ L` (the relations);
* `w(1)_p = 0` (vanishing on `N`).

When `G` is a topological group, `N` is open and `ρ` is constant modulo `a` along the cosets of
`N` (`a ∣ ρ(gm) - ρ(g)` entrywise for `m ∈ N`), the kernel of its image under a ring homomorphism
`ev : Λ → O` on `(O/(ev a))^((G ⧸ N) × n)` is the Selmer module of the cocycles for `ev ∘ ρ`
vanishing on `X ∪ N` and obeying `ev(L)` (`TauCeti.cocycleSelmerModuleEquivKer`). Without these
hypotheses it need not present that Selmer module. -/
def cocycleSelmerMatrix (ρ : G → Matrix n n Λ) (X : Set G) (L : Set (G →₀ Matrix n n Λ)) :
    Matrix (((G ⧸ N) × (G ⧸ N) × n) ⊕ (X × n) ⊕ (L × n) ⊕ n) ((G ⧸ N) × n) Λ :=
  Matrix.fromRows
    (Matrix.of fun r k ↦ (if k = (r.fst * r.snd.fst, r.snd.snd) then 1 else 0) -
      (if k = (r.fst, r.snd.snd) then 1 else 0) -
        if k.fst = r.snd.fst then ρ r.fst.out r.snd.snd k.snd else 0) <|
  Matrix.fromRows (Matrix.of fun r k ↦ if k = (((r.fst.val : G) : G ⧸ N), r.snd) then 1 else 0) <|
  Matrix.fromRows
    (Matrix.of fun r k ↦ ∑ g ∈ r.fst.val.support,
      if (g : G ⧸ N) = k.fst then r.fst.val g r.snd k.snd else 0)
    (Matrix.of fun p k ↦ if k = (1, p) then 1 else 0)

variable {N} {O : Type*} [CommRing O]

/-- **The equations of the Selmer system.** A function `w : (G ⧸ N) × n → B` lies in the kernel of
the image of `TauCeti.cocycleSelmerMatrix N ρ X L` under `ev` exactly when it satisfies the
cocycle identity at the chosen representatives, vanishes at the classes of `X` and at `1`, and
obeys the images of the relations. -/
theorem mem_ker_map_cocycleSelmerMatrix_iff {B : Type*} [AddCommGroup B] [Module O B]
    {ρ : G → Matrix n n Λ} {X : Set G} {L : Set (G →₀ Matrix n n Λ)} {ev : Λ →+* O}
    {w : (G ⧸ N) × n → B} :
    w ∈ ((cocycleSelmerMatrix N ρ X L).map ev).ker B ↔
      (∀ i j p, w (i * j, p) = w (i, p) + ∑ s, ev (ρ i.out p s) • w (j, s)) ∧
      (∀ g ∈ X, ∀ p, w (g, p) = 0) ∧
      (∀ R ∈ L, ∀ p, ∑ g ∈ R.support, ∑ s, ev (R g p s) • w (g, s) = 0) ∧
      ∀ p, w (1, p) = 0 := by
  simp only [Matrix.mem_ker, Sum.forall, Matrix.map_apply, cocycleSelmerMatrix,
    Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.of_apply, Prod.forall,
    Subtype.forall, map_sub, map_sum, apply_ite ev, map_one, map_zero, sub_smul, ite_smul,
    one_smul, zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_smul]
  refine and_congr (forall₃_congr fun i j p ↦ ?_) (and_congr Iff.rfl (and_congr
    (forall₂_congr fun R _ ↦ forall_congr' fun p ↦ ?_) Iff.rfl))
  · rw [Fintype.sum_prod_type]
    simp only [sub_sub, sub_eq_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · rw [Finset.sum_comm]
    refine Eq.congr_left (Finset.sum_congr rfl fun g _ ↦ ?_)
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [N.Normal] [Fintype (G ⧸ N)] [DecidableEq (G ⧸ N)] in
/-- A cocycle vanishing on `N` is constant on the cosets of `N`, so it is determined by its values
at the chosen representatives. -/
private theorem apply_out_mk_eq {A V : Type*} [Semiring A] [AddCommMonoid V] [Module A V]
    {ρ' : G → A} {c : G → V} (hcoc : ∀ g h, c (g * h) = c g + ρ' g • c h)
    (hN : ∀ m ∈ N, c m = 0) (g : G) : c (g : G ⧸ N).out = c g := by
  obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul N g
  rw [hm, hcoc, hN m m.property, smul_zero, add_zero]

omit [Group G] in
/-- The relation `ev(R)` applied to a function `c : G → Bⁿ` has `p`-th coordinate
`∑_g ∑_s ev(R(g)_{ps}) c(g)_s`. -/
private theorem linearCombination_mapRange_mapMatrix_apply {B : Type*} [AddCommGroup B]
    [Module O B] (ev : Λ →+* O) (R : G →₀ Matrix n n Λ) (c : G → n → B) (p : n) :
    Finsupp.linearCombination (Matrix n n O) c (Finsupp.mapRange ev.mapMatrix (map_zero _) R) p =
      ∑ g ∈ R.support, ∑ s, ev (R g p s) • c g s := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp), Finsupp.sum,
    Finset.sum_apply]
  simp [Matrix.Module.smul_apply]

variable [TopologicalSpace G] [SeparatelyContinuousMul G] {a : Λ} {ρ : G → Matrix n n Λ} {X : Set G}
  {L : Set (G →₀ Matrix n n Λ)}

omit [SeparatelyContinuousMul G] in
/-- A member of the Selmer module, read at the chosen representatives, solves the system. -/
private theorem apply_out_mem_ker {ev : Λ →+* O} {c : G → n → O ⧸ Ideal.span {ev a}}
    (hc : c ∈ cocycleSelmerModule O (n → O ⧸ Ideal.span {ev a}) (fun g ↦ ev.mapMatrix (ρ g))
      (X ∪ N) (Finsupp.mapRange ev.mapMatrix (map_zero _) '' L)) :
    (fun k : (G ⧸ N) × n ↦ c k.fst.out k.snd) ∈
      ((cocycleSelmerMatrix N ρ X L).map ev).ker (O ⧸ Ideal.span {ev a}) := by
  obtain ⟨-, hcoc, hX, hL⟩ := mem_cocycleSelmerModule_iff.1 hc
  have hout := apply_out_mk_eq hcoc fun m hm ↦ hX m (.inr hm)
  refine mem_ker_map_cocycleSelmerMatrix_iff.2 ⟨fun i j p ↦ ?_, fun g hg p ↦ ?_,
    fun R hR p ↦ ?_, fun p ↦ ?_⟩
  · -- `i * j` is the class of `i.out * j.out`, at which `c` agrees with its value at `(i * j).out`.
    have h := congr_fun ((hout (i.out * j.out)).trans (hcoc i.out j.out)) p
    simpa [QuotientGroup.out_eq', Matrix.Module.smul_apply] using h
  · rw [hout, hX g (.inl hg), Pi.zero_apply]
  · have := congr_fun (hL _ ⟨R, hR, rfl⟩) p
    rw [linearCombination_mapRange_mapMatrix_apply] at this
    simpa only [hout, Pi.zero_apply] using this
  · rw [← QuotientGroup.mk_one, hout, hX 1 (.inr N.one_mem), Pi.zero_apply]

/-- A solution of the system, extended to `G` along the cosets of `N`, is a member of the Selmer
module. -/
private theorem mem_cocycleSelmerModule_of_mem_ker (hN : IsOpen (N : Set G))
    (hρ : ∀ g, ∀ m ∈ N, ∀ p s, a ∣ ρ (g * m) p s - ρ g p s) {ev : Λ →+* O}
    {w : (G ⧸ N) × n → O ⧸ Ideal.span {ev a}}
    (hw : w ∈ ((cocycleSelmerMatrix N ρ X L).map ev).ker (O ⧸ Ideal.span {ev a})) :
    (fun (g : G) p ↦ w (g, p)) ∈ cocycleSelmerModule O (n → O ⧸ Ideal.span {ev a})
      (fun g ↦ ev.mapMatrix (ρ g)) (X ∪ N) (Finsupp.mapRange ev.mapMatrix (map_zero _) '' L) := by
  obtain ⟨hcoc, hX, hL, h1⟩ := mem_ker_map_cocycleSelmerMatrix_iff.1 hw
  have := QuotientGroup.discreteTopology hN
  refine mem_cocycleSelmerModule_iff.2 ⟨(IsLocallyConstant.of_discrete
      fun (q : G ⧸ N) (p : n) ↦ w (q, p)).comp_continuous QuotientGroup.continuous_mk,
    fun g h ↦ funext fun p ↦ ?_, fun g hg ↦ funext fun p ↦ ?_, ?_⟩
  · -- The system uses the representative `g * m` of `gN`, at which `ρ` agrees with `ρ g` mod `a`.
    obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul N g
    have := hcoc g h p
    rw [hm] at this
    simp only [QuotientGroup.mk_mul, this, Pi.add_apply, Matrix.Module.smul_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs : ev (ρ (g * m) p s) - ev (ρ g p s) ∈ Ideal.span {ev a} :=
      Ideal.mem_span_singleton.2 (by simpa only [map_sub] using map_dvd ev (hρ g m m.property p s))
    rw [Algebra.smul_def, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq.2 hs]
  · rcases hg with hg | hg
    · exact hX g hg p
    · rw [(QuotientGroup.eq_one_iff g).2 hg]
      exact h1 p
  · rintro _ ⟨R, hR, rfl⟩
    exact funext fun p ↦ (linearCombination_mapRange_mapMatrix_apply ev R _ p).trans (hL R hR p)

variable (N ρ X L) in
/-- **The Selmer module at every specialisation is the kernel of one matrix.** Let `N` be an open
normal subgroup of finite index and `ρ : G → Mₙ(Λ)` constant modulo `a` along the cosets of `N`.
For every ring homomorphism `ev : Λ → O`, the Selmer module of the locally constant cocycles
`G → (O/(ev a))ⁿ` for `ev ∘ ρ` that vanish on `X ∪ N` and obey `ev(L)` is isomorphic, through
evaluation at the chosen representatives of `G ⧸ N`, to the kernel of the image of
`TauCeti.cocycleSelmerMatrix N ρ X L` under `ev`. -/
def cocycleSelmerModuleEquivKer (hN : IsOpen (N : Set G))
    (hρ : ∀ g, ∀ m ∈ N, ∀ p s, a ∣ ρ (g * m) p s - ρ g p s) (ev : Λ →+* O) :
    cocycleSelmerModule O (n → O ⧸ Ideal.span {ev a}) (fun g ↦ ev.mapMatrix (ρ g))
        (X ∪ N) (Finsupp.mapRange ev.mapMatrix (map_zero _) '' L) ≃ₗ[O]
      ((cocycleSelmerMatrix N ρ X L).map ev).ker (O ⧸ Ideal.span {ev a}) where
  toFun c := ⟨fun k ↦ c.val k.fst.out k.snd, apply_out_mem_ker c.property⟩
  invFun w := ⟨fun g p ↦ w.val (g, p), mem_cocycleSelmerModule_of_mem_ker hN hρ w.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv c := Subtype.ext <| funext fun g ↦ by
    obtain ⟨-, hcoc, hX, -⟩ := mem_cocycleSelmerModule_iff.1 c.property
    exact apply_out_mk_eq hcoc (fun m hm ↦ hX m (.inr hm)) g
  right_inv w := Subtype.ext <| funext fun k ↦ by
    simp only [QuotientGroup.out_eq']

/-- The equivalence evaluates a cocycle at the chosen representatives of `G ⧸ N`. -/
@[simp]
theorem coe_cocycleSelmerModuleEquivKer_apply (hN : IsOpen (N : Set G))
    (hρ : ∀ g, ∀ m ∈ N, ∀ p s, a ∣ ρ (g * m) p s - ρ g p s) (ev : Λ →+* O)
    (c : cocycleSelmerModule O (n → O ⧸ Ideal.span {ev a}) (fun g ↦ ev.mapMatrix (ρ g))
      (X ∪ N) (Finsupp.mapRange ev.mapMatrix (map_zero _) '' L)) (k : (G ⧸ N) × n) :
    (cocycleSelmerModuleEquivKer N ρ X L hN hρ ev c : (G ⧸ N) × n → O ⧸ Ideal.span {ev a}) k =
      (c : G → n → O ⧸ Ideal.span {ev a}) k.fst.out k.snd :=
  (rfl)

/-- The inverse equivalence sends `w` to the cocycle `g ↦ w(gN, ·)`. -/
@[simp]
theorem coe_cocycleSelmerModuleEquivKer_symm_apply (hN : IsOpen (N : Set G))
    (hρ : ∀ g, ∀ m ∈ N, ∀ p s, a ∣ ρ (g * m) p s - ρ g p s) (ev : Λ →+* O)
    (w : ((cocycleSelmerMatrix N ρ X L).map ev).ker (O ⧸ Ideal.span {ev a})) (g : G) (p : n) :
    ((cocycleSelmerModuleEquivKer N ρ X L hN hρ ev).symm w : G → n → O ⧸ Ideal.span {ev a}) g p =
      (w : (G ⧸ N) × n → O ⧸ Ideal.span {ev a}) (g, p) :=
  (rfl)

/-- **Selmer lengths at all specialisations from one set of minors.** For a ring homomorphism `ev`
from `Λ` to a discrete valuation ring `O` with `ev a ≠ 0`, the length of the Selmer module of the
cocycles `G → (O/(ev a))ⁿ` for `ev ∘ ρ` vanishing on `X ∪ N` and obeying `ev(L)` is the least
valuation of `ev(P)`, `P` running over the maximal minors of `TauCeti.cocycleSelmerMatrix N ρ X L`
stacked on `a • 1`. -/
theorem isLeast_length_cocycleSelmerModule [IsDomain O] [IsDiscreteValuationRing O]
    (hN : IsOpen (N : Set G)) (hρ : ∀ g, ∀ m ∈ N, ∀ p s, a ∣ ρ (g * m) p s - ρ g p s)
    (ev : Λ →+* O) (ha : ev a ≠ 0) :
    IsLeast ((fun P ↦ addVal O (ev P)) '' (cocycleSelmerMatrix N ρ X L).rowLatticeMinors a)
      (length O (cocycleSelmerModule O (n → O ⧸ Ideal.span {ev a}) (fun g ↦ ev.mapMatrix (ρ g))
        (X ∪ N) (Finsupp.mapRange ev.mapMatrix (map_zero _) '' L))) := by
  rw [(cocycleSelmerModuleEquivKer N ρ X L hN hρ ev).length_eq]
  exact Matrix.isLeast_length_ker _ a ev ha

/-- **A minor attaining the Selmer length at one point bounds it at every point.** Given a
specialisation `ev₀ : Λ → O₀` to a discrete valuation ring with `ev₀ a ≠ 0`, some maximal minor
`P` of `TauCeti.cocycleSelmerMatrix N ρ X L` stacked on `a • 1` has `v(ev₀ P)` equal to the length
of the Selmer module at `ev₀`, and the length of the Selmer module at every specialisation `ev` to a
discrete valuation ring with `ev a ≠ 0` is at most `v(ev P)`. -/
theorem exists_mem_rowLatticeMinors_length_cocycleSelmerModule {O₀ : Type*} [CommRing O₀]
    [IsDomain O₀] [IsDiscreteValuationRing O₀] (hN : IsOpen (N : Set G))
    (hρ : ∀ g, ∀ m ∈ N, ∀ p s, a ∣ ρ (g * m) p s - ρ g p s) (ev₀ : Λ →+* O₀) (ha₀ : ev₀ a ≠ 0) :
    ∃ P ∈ (cocycleSelmerMatrix N ρ X L).rowLatticeMinors a,
      addVal O₀ (ev₀ P) = length O₀ (cocycleSelmerModule O₀ (n → O₀ ⧸ Ideal.span {ev₀ a})
        (fun g ↦ ev₀.mapMatrix (ρ g)) (X ∪ N) (Finsupp.mapRange ev₀.mapMatrix (map_zero _) '' L)) ∧
      ∀ (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ev : Λ →+* O),
        ev a ≠ 0 → length O (cocycleSelmerModule O (n → O ⧸ Ideal.span {ev a})
          (fun g ↦ ev.mapMatrix (ρ g)) (X ∪ N) (Finsupp.mapRange ev.mapMatrix (map_zero _) '' L)) ≤
            addVal O (ev P) := by
  obtain ⟨⟨P, hP, hPeq⟩, -⟩ := isLeast_length_cocycleSelmerModule (L := L) hN hρ ev₀ ha₀
  exact ⟨P, hP, hPeq, fun O _ _ _ ev ha ↦
    (isLeast_length_cocycleSelmerModule hN hρ ev ha).2 ⟨P, hP, rfl⟩⟩

end System

section PolynomialTwist

variable {G : Type*} {O : Type*} [CommSemiring O] {σ : Type*} [Fintype σ] {q : ℕ}

/-- **The polynomial twist** `ψ_X(g) = ∏_j (1 + X_j)^(h_j(g))` in `O[X_j : j ∈ σ]`, with the
exponents `h_j(g) ∈ ℤ/q` read through `ZMod.val`: in `[0, q)` when `q > 0`, and as the absolute
value of the integer `h_j(g)` when `q = 0`. Specialising `X_j` to `ζ_j - 1` gives
`g ↦ ∏_j ζ_j^(h_j(g))` (`TauCeti.eval₂_sub_one_polynomialTwist`); when `q > 0`, the `ζ_j` are
`q`-th roots of unity and the `h_j` are homomorphisms, this is a character of `G`. -/
def polynomialTwist (h : σ → G → ZMod q) (g : G) : MvPolynomial σ O :=
  ∏ j, (1 + MvPolynomial.X j) ^ (h j g).val

/-- The specialisation of the polynomial twist at a point `x` over `e : O → O'` is
`∏_j (1 + x_j)^(h_j(g))`. -/
@[simp]
theorem eval₂_polynomialTwist {O' : Type*} [CommSemiring O'] (e : O →+* O') (x : σ → O')
    (h : σ → G → ZMod q) (g : G) :
    MvPolynomial.eval₂ e x (polynomialTwist h g) = ∏ j, (1 + x j) ^ (h j g).val := by
  simp [polynomialTwist, MvPolynomial.eval₂_prod]

/-- The polynomial twist is `1` at an element where all the `h_j` vanish. -/
theorem polynomialTwist_eq_one {h : σ → G → ZMod q} {g : G} (hg : ∀ j, h j g = 0) :
    polynomialTwist (O := O) h g = 1 := by
  simp [polynomialTwist, hg]

/-- At `X_j = ζ_j - 1` the polynomial twist is the product `∏_j ζ_j^(h_j(g))`. -/
theorem eval₂_sub_one_polynomialTwist {O' : Type*} [CommRing O'] (e : O →+* O')
    (ζ : σ → O') (h : σ → G → ZMod q) (g : G) :
    MvPolynomial.eval₂ e (fun j ↦ ζ j - 1) (polynomialTwist h g) = ∏ j, ζ j ^ (h j g).val := by
  simp

end PolynomialTwist

section PolynomialTwistMatrix

variable {G O : Type*} [CommRing O] {σ : Type*} [Fintype σ] {q : ℕ} {n : Type*}

/-- **The polynomial twist of a matrix-valued map** `g ↦ ψ_X(g) ρ(g)` over `O[X_j : j ∈ σ]`.
Its specialisations are the matrix-valued maps `g ↦ ψ_x(g) e(ρ(g))`
(`TauCeti.mapMatrix_eval₂Hom_polynomialTwistMatrix`); they are twists of the representation `e ∘ ρ`
by characters when `ρ` is a representation, `q > 0`, the `h_j` are homomorphisms and the `x_j + 1`
are `q`-th roots of unity. -/
def polynomialTwistMatrix (ρ : G → Matrix n n O) (h : σ → G → ZMod q) (g : G) :
    Matrix n n (MvPolynomial σ O) :=
  (polynomialTwist h g : MvPolynomial σ O) • (ρ g).map MvPolynomial.C

/-- The entries of the polynomial twist of `ρ` are `ψ_X(g) ρ(g)_{ps}`. -/
@[simp]
theorem polynomialTwistMatrix_apply (ρ : G → Matrix n n O) (h : σ → G → ZMod q) (g : G)
    (p s : n) :
    polynomialTwistMatrix ρ h g p s = polynomialTwist h g * MvPolynomial.C (ρ g p s) := by
  simp [polynomialTwistMatrix]

/-- The specialisation of `TauCeti.polynomialTwistMatrix ρ h` at `x` over `e : O → O'` is the matrix
`ψ_x(g) e(ρ(g))`. -/
theorem mapMatrix_eval₂Hom_polynomialTwistMatrix [Fintype n] [DecidableEq n] {O' : Type*}
    [CommRing O'] (e : O →+* O') (x : σ → O') (ρ : G → Matrix n n O) (h : σ → G → ZMod q) (g : G) :
    (MvPolynomial.eval₂Hom e x).mapMatrix (polynomialTwistMatrix ρ h g) =
      (∏ j, (1 + x j) ^ (h j g).val) • (ρ g).map e := by
  ext p s
  simp

/-- If the `h_j` are constant along the cosets of `N` and `ρ` is constant modulo `a` there, then
the polynomial twist `TauCeti.polynomialTwistMatrix ρ h` is constant modulo `a` there. -/
theorem C_dvd_polynomialTwistMatrix_mul_sub [Group G] {N : Subgroup G} {ρ : G → Matrix n n O}
    {h : σ → G → ZMod q} {a : O} (hh : ∀ j g, ∀ m ∈ N, h j (g * m) = h j g)
    (hρ : ∀ g, ∀ m ∈ N, ∀ p s, a ∣ ρ (g * m) p s - ρ g p s) (g : G) {m : G} (hm : m ∈ N)
    (p s : n) :
    MvPolynomial.C a ∣ polynomialTwistMatrix ρ h (g * m) p s - polynomialTwistMatrix ρ h g p s := by
  have hψ : polynomialTwist (O := O) h (g * m) = polynomialTwist h g := by
    simp [polynomialTwist, hh _ g m hm]
  simp only [polynomialTwistMatrix_apply, hψ, ← mul_sub, ← map_sub]
  exact dvd_mul_of_dvd_right (map_dvd MvPolynomial.C (hρ g m hm p s)) _

/-- **The specialised polynomial twist acts on `(O'/(e(a)))ⁿ` alike on each coset `gN`.** If the
`h_j : G → ℤ/q` are constant along the cosets of `N` and `ρ : G → Mₙ(O)` is constant modulo `a`
along them, then for every `e : O → O'` and `x ∈ O'^σ` the matrices `ψ_x(g) e(ρ(g))`, where
`ψ_x(g)` is the polynomial twist `TauCeti.polynomialTwist h g` evaluated at `x` (that is
`∏_j (1 + x_j)^(h_j(g))`, `TauCeti.eval₂_polynomialTwist`), act on `(O'/(e(a)))ⁿ` in the same
way for `g` and `gm` whenever `m ∈ N`. -/
theorem smul_polynomialTwist_mul_eq [Fintype n] [DecidableEq n] [Group G] {O' : Type*}
    [CommRing O'] {N : Subgroup G} {ρ : G → Matrix n n O} {h : σ → G → ZMod q}
    {a : O} (hh : ∀ j g, ∀ m ∈ N, h j (g * m) = h j g)
    (hρ : ∀ g, ∀ m ∈ N, ∀ p s, a ∣ ρ (g * m) p s - ρ g p s) (e : O →+* O') (x : σ → O') (g : G)
    {m : G} (hm : m ∈ N) (v : n → O' ⧸ Ideal.span {e a}) :
    (MvPolynomial.eval₂ e x (polynomialTwist h (g * m)) • (ρ (g * m)).map e) • v =
      (MvPolynomial.eval₂ e x (polynomialTwist h g) • (ρ g).map e) • v := by
  -- the two twist matrices are congruent modulo `C a`, which specialises to `e a`
  have key := Matrix.map_smul_eq_of_dvd_sub (C_dvd_polynomialTwistMatrix_mul_sub hh hρ g hm)
    (MvPolynomial.eval₂Hom e x)
  rw [MvPolynomial.eval₂Hom_C] at key
  simpa only [← RingHom.mapMatrix_apply, mapMatrix_eval₂Hom_polynomialTwistMatrix,
    eval₂_polynomialTwist] using key v

/-- **The specialised polynomial twist matrix.** Evaluating `TauCeti.polynomialTwistMatrix ρ h`
at `x` over `e : O → O'` gives the matrices `ψ_x(g) e(ρ(g))`, the modulus `C a` becomes `e a` and
the relations `C(L)` become `e(L)`, so the two Selmer modules have the same length. -/
theorem length_cocycleSelmerModule_eval₂Hom_polynomialTwistMatrix [Fintype n] [DecidableEq n]
    [Mul G] [TopologicalSpace G] {ρ : G → Matrix n n O} {h : σ → G → ZMod q} {a : O} {X : Set G}
    {L : Set (G →₀ Matrix n n O)} {O' : Type*} [CommRing O'] (e : O →+* O') (x : σ → O') :
    length O' (cocycleSelmerModule O'
        (n → O' ⧸ Ideal.span {MvPolynomial.eval₂Hom e x (MvPolynomial.C a)})
        (fun g ↦ (MvPolynomial.eval₂Hom e x).mapMatrix (polynomialTwistMatrix ρ h g)) X
        (Finsupp.mapRange (MvPolynomial.eval₂Hom e x).mapMatrix (map_zero _) ''
          (Finsupp.mapRange MvPolynomial.C.mapMatrix (map_zero _) '' L))) =
      length O' (cocycleSelmerModule O' (n → O' ⧸ Ideal.span {e a})
        (fun g ↦ (∏ j, (1 + x j) ^ (h j g).val) • (ρ g).map e) X
        (Finsupp.mapRange e.mapMatrix (map_zero _) '' L)) := by
  have hL : Finsupp.mapRange (MvPolynomial.eval₂Hom e x).mapMatrix (map_zero _) ''
      (Finsupp.mapRange MvPolynomial.C.mapMatrix (map_zero _) '' L) =
        Finsupp.mapRange e.mapMatrix (map_zero _) '' L := by
    rw [Set.image_image]
    exact Set.image_congr fun R _ ↦ Finsupp.ext fun g ↦ Matrix.ext fun p s ↦ by simp
  have hρ' : (fun g ↦ (MvPolynomial.eval₂Hom e x).mapMatrix (polynomialTwistMatrix ρ h g)) =
      fun g ↦ (∏ j, (1 + x j) ^ (h j g).val) • (ρ g).map e :=
    funext fun g ↦ mapMatrix_eval₂Hom_polynomialTwistMatrix e x ρ h g
  rw [MvPolynomial.eval₂Hom_C, hρ', hL]

/-- **Selmer lengths of all polynomial twists from one set of polynomials.** Let `N` be an open
normal subgroup of finite index, `h_j : G → ℤ/q` constant along the cosets of `N`, and
`ρ : G → Mₙ(O)` constant modulo `a` along them. For every homomorphism `e : O → O'` to a discrete
valuation ring with `e a ≠ 0` and every `x ∈ O'^σ`, the length of the Selmer module of the cocycles
`G → (O'/(e a))ⁿ` for the matrix-valued map `g ↦ ψ_x(g) e(ρ(g))` vanishing on `X ∪ N` and obeying
`e(L)` is the least valuation of `P(x)` for `P` among the maximal minors of the Selmer matrix of
`TauCeti.polynomialTwistMatrix ρ h` over `O[X_j]`, stacked on `a • 1`. -/
theorem isLeast_length_cocycleSelmerModule_polynomialTwist [Fintype n] [DecidableEq n] [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] {N : Subgroup G} [N.Normal] [Fintype (G ⧸ N)]
    [DecidableEq (G ⧸ N)]
    {ρ : G → Matrix n n O} {h : σ → G → ZMod q} {a : O} {X : Set G} {L : Set (G →₀ Matrix n n O)}
    (hN : IsOpen (N : Set G)) (hh : ∀ j g, ∀ m ∈ N, h j (g * m) = h j g)
    (hρ : ∀ g, ∀ m ∈ N, ∀ p s, a ∣ ρ (g * m) p s - ρ g p s) {O' : Type*} [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] (e : O →+* O') (x : σ → O') (ha : e a ≠ 0) :
    IsLeast ((fun P ↦ addVal O' (MvPolynomial.eval₂Hom e x P)) ''
        (cocycleSelmerMatrix N (polynomialTwistMatrix ρ h) X
          (Finsupp.mapRange MvPolynomial.C.mapMatrix (map_zero _) '' L)).rowLatticeMinors
          (MvPolynomial.C a))
      (length O' (cocycleSelmerModule O' (n → O' ⧸ Ideal.span {e a})
        (fun g ↦ (∏ j, (1 + x j) ^ (h j g).val) • (ρ g).map e) (X ∪ N)
        (Finsupp.mapRange e.mapMatrix (map_zero _) '' L))) := by
  have := isLeast_length_cocycleSelmerModule (L := Finsupp.mapRange MvPolynomial.C.mapMatrix
    (map_zero _) '' L) (X := X) hN (C_dvd_polynomialTwistMatrix_mul_sub hh hρ)
    (MvPolynomial.eval₂Hom e x) (by simpa using ha)
  rwa [length_cocycleSelmerModule_eval₂Hom_polynomialTwistMatrix] at this

end PolynomialTwistMatrix

end TauCeti
