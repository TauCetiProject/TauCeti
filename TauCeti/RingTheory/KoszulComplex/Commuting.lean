/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Pi
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# The cohomological Koszul complex of a commuting family of endomorphisms

Let `D : ι → Module.End R M` be a family of endomorphisms of a module `M`, indexed by a linearly
ordered type `ι`. A Koszul cochain is a family `ω : Finset ι → M`, the coefficient `ω J` being
the coefficient of the exterior monomial `e_J = e_{j₁} ∧ ⋯ ∧ e_{j_q}` (`j₁ < ⋯ < j_q`); the
cochains of degree `q` are those supported on index sets of cardinality `q`
(`TauCeti.koszulCochains`). The Koszul differential (`TauCeti.koszulCochainDifferential`) is
`d = ∑ⱼ e_j ∧ D j`, that is

`(d ω) J = ∑_{j ∈ J} (-1) ^ #{i ∈ J | i < j} • D j (ω (J.erase j))`,

the sign being the shuffle sign `TauCeti.ExteriorAlgebra.basisEraseSign j J` that moves `j` to
the front of `J`. It raises the degree by one, and it squares to zero as soon as the `D j`
commute pairwise (`TauCeti.koszulCochainDifferential_koszulCochainDifferential`), since the two
orders of applying `D j` and `D k` carry opposite signs. When the `D j` are multiplications by
elements `x_j` of a commutative ring this is the cohomological Koszul complex `K^•(x; M)`; in
general it is the Koszul complex of `M` regarded as a module over the polynomial ring through
the commuting operators.

The main example is the twisted de Rham complex `(Ω^•(T), d + dφ ∧)` of a split torus `T`,
written in the basis `dlog x_J` of differential forms: it is the Koszul complex of the twisted
Euler operators `x_j ∂/∂x_j + x_j ∂φ/∂x_j` on the Laurent polynomial ring.

The Koszul contraction `ι_i` (`TauCeti.koszulCochainContraction`), the interior product with
the dual basis vector `e_i^*`, satisfies Cartan's formula `d ∘ ι_i + ι_i ∘ d = D i`
(`TauCeti.koszulCochainDifferential_koszulCochainContraction_add`) for any family. When the
`D j` commute pairwise, `D i` acting on the coefficients is a chain endomorphism of the Koszul
complex and `ι_i` is a null-homotopy of it, so `D i` annihilates Koszul cohomology.

For a finite index type, the top-degree cochains are all cocycles, and the top cohomology is
the cokernel `M ⧸ ∑ᵢ range (D i)` of the family (`TauCeti.koszulTopCohomologyEquiv`).

## Main definitions

* `TauCeti.koszulCochains R ι M q`: the cochains of degree `q`.
* `TauCeti.koszulCochainsEquiv R ι M q`: a cochain of degree `q` is the family of its coefficients
  on the index sets of cardinality `q`.
* `TauCeti.koszulCochainDifferential D`: the Koszul differential.
* `TauCeti.koszulCocycles D q` and `TauCeti.koszulCoboundaries D q`: the cocycles and the
  coboundaries of degree `q`.
* `TauCeti.koszulCochainContraction R i`: the Koszul contraction by the coordinate `i`.
* `TauCeti.koszulCocyclesCardEquiv D`: a top-degree cocycle is its coefficient on the full
  index set.
* `TauCeti.koszulTopCohomologyEquiv D`: the top cohomology is `M ⧸ ∑ᵢ range (D i)`.

## Main results

* `TauCeti.koszulCochainDifferential_mem_koszulCochains`: `d` raises the degree by one.
* `TauCeti.koszulCochainDifferential_koszulCochainDifferential`: `d ∘ d = 0` for a commuting
  family.
* `TauCeti.koszulCochainDifferential_comp`: a linear map that intertwines two families of
  endomorphisms intertwines their Koszul differentials.
* `TauCeti.koszulCochainDifferential_mem_pi`: if each `D j` maps `P (J.erase j)` into `Q J`,
  the Koszul differential maps cochains with coefficients in `P` to cochains with coefficients in
  `Q`; this is how a filtration of `M` compatible with the `D j` filters the Koszul complex.
* `TauCeti.koszulCoboundaries_le_koszulCocycles`: coboundaries are cocycles.
* `TauCeti.koszulCochainDifferential_koszulCochainContraction_add`: Cartan's formula
  `d ∘ ι_i + ι_i ∘ d = D i`, which holds for any family.
* `TauCeti.comp_mem_koszulCoboundaries_of_mem_koszulCocycles`: applying `D i` to the
  coefficients of a cocycle gives a coboundary.
* `TauCeti.map_koszulCoboundaries_card`: the coefficients of the top-degree coboundaries on the
  full index set are exactly the elements of `∑ᵢ range (D i)`.

## References

* [The Stacks Project, Tag 0621](https://stacks.math.columbia.edu/tag/0621), for the Koszul
  complex of a sequence of elements.
* A. Adolphson and S. Sperber, *On twisted de Rham cohomology*, Nagoya Math. J. 146 (1997),
  for the twisted de Rham complex of a torus as the Koszul complex of the twisted Euler
  operators.
-/

public section

open Finset TauCeti.ExteriorAlgebra

namespace TauCeti

section Semiring

variable (R ι M : Type*) [Semiring R] [AddCommGroup M] [Module R M]

/-- The **Koszul cochains of degree `q`**: the families `ω : Finset ι → M` supported on index
sets of cardinality `q`. The coefficient `ω J` is that of the exterior monomial `e_J`. -/
def koszulCochains (q : ℕ) : Submodule R (Finset ι → M) where
  carrier := {ω | ∀ J : Finset ι, #J ≠ q → ω J = 0}
  add_mem' hω hω' J hJ := by simp [hω J hJ, hω' J hJ]
  zero_mem' _ _ := rfl
  smul_mem' r ω hω J hJ := by simp [hω J hJ]

variable {R ι M}

@[simp]
theorem mem_koszulCochains {q : ℕ} {ω : Finset ι → M} :
    ω ∈ koszulCochains R ι M q ↔ ∀ J : Finset ι, #J ≠ q → ω J = 0 :=
  Iff.rfl

variable (R ι M) in
/-- The Koszul cochains of degree `q` are the families of coefficients indexed by the index sets
of cardinality `q`. -/
def koszulCochainsEquiv (q : ℕ) :
    koszulCochains R ι M q ≃ₗ[R] (Set.powersetCard ι q → M) :=
  have h : koszulCochains R ι M q =
      ⨅ J ∈ (Set.powersetCard ι q)ᶜ, LinearMap.ker (LinearMap.proj J) := by
    ext
    simp [mem_koszulCochains]
  haveI : DecidablePred (· ∈ Set.powersetCard ι q) := fun J ↦
    decidable_of_iff (#J = q) Set.powersetCard.mem_iff.symm
  LinearEquiv.ofEq _ _ h ≪≫ₗ
    LinearMap.iInfKerProjEquiv R (fun _ ↦ M) disjoint_compl_right (Set.union_compl_self _).ge

/-- `koszulCochainsEquiv` sends a cochain to its coefficients. -/
@[simp]
theorem koszulCochainsEquiv_apply {q : ℕ} (ω : koszulCochains R ι M q)
    (s : Set.powersetCard ι q) : koszulCochainsEquiv R ι M q ω s = ω.val s.val :=
  (rfl)

/-- The cochain with coefficients `v` has the coefficient `v s` on an index set `s` of
cardinality `q`. -/
@[simp]
theorem koszulCochainsEquiv_symm_apply_coe {q : ℕ} (v : Set.powersetCard ι q → M)
    (s : Set.powersetCard ι q) :
    ((koszulCochainsEquiv R ι M q).symm v).val s.val = v s := by
  rw [← koszulCochainsEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Above the number of indices there are no nonzero cochains. -/
theorem koszulCochains_eq_bot [Fintype ι] {q : ℕ} (hq : Fintype.card ι < q) :
    koszulCochains R ι M q = ⊥ := by
  refine eq_bot_iff.mpr fun ω hω ↦ (Submodule.mem_bot R).mpr
    (funext fun J ↦ mem_koszulCochains.mp hω J ?_)
  have := J.card_le_univ
  omega

variable [LinearOrder ι] (D : ι → Module.End R M)

/-- The **Koszul differential** `d = ∑ⱼ e_j ∧ D j` of a family of endomorphisms `D`, on the
cochains `Finset ι → M`: the coefficient of `J` in `d ω` is
`∑_{j ∈ J} (-1) ^ #{i ∈ J | i < j} • D j (ω (J.erase j))`, the sign
`TauCeti.ExteriorAlgebra.basisEraseSign j J` being the shuffle sign of `e_j ∧ e_{J.erase j}`. -/
noncomputable def koszulCochainDifferential : Module.End R (Finset ι → M) :=
  LinearMap.pi fun J ↦ ∑ j ∈ J, basisEraseSign j J • (D j ∘ₗ LinearMap.proj (J.erase j))

@[simp]
theorem koszulCochainDifferential_apply (ω : Finset ι → M) (J : Finset ι) :
    koszulCochainDifferential D ω J = ∑ j ∈ J, basisEraseSign j J • D j (ω (J.erase j)) := by
  simp [koszulCochainDifferential]

/-- The coefficient of `J` in the Koszul differential of `ω` only depends on the coefficients of `ω`
on the index sets `J ∖ {j}` with `j ∈ J`. -/
theorem koszulCochainDifferential_apply_congr {ω ω' : Finset ι → M} {J : Finset ι}
    (h : ∀ j ∈ J, ω (J.erase j) = ω' (J.erase j)) :
    koszulCochainDifferential D ω J = koszulCochainDifferential D ω' J := by
  simp only [koszulCochainDifferential_apply]
  exact sum_congr rfl fun j hj ↦ by rw [h j hj]

/-- The Koszul differential raises the degree of a cochain by one. -/
theorem koszulCochainDifferential_mem_koszulCochains {q : ℕ} {ω : Finset ι → M}
    (hω : ω ∈ koszulCochains R ι M q) :
    koszulCochainDifferential D ω ∈ koszulCochains R ι M (q + 1) := by
  rw [mem_koszulCochains] at hω ⊢
  intro J hJ
  rw [koszulCochainDifferential_apply]
  refine sum_eq_zero fun j hj ↦ ?_
  have := card_pos.mpr ⟨j, hj⟩
  rw [hω (J.erase j) (by rw [card_erase_of_mem hj]; omega), map_zero, smul_zero]

/-- The Koszul differential is additive in the family of endomorphisms. -/
theorem koszulCochainDifferential_add (D' : ι → Module.End R M) :
    koszulCochainDifferential (D + D') =
      koszulCochainDifferential D + koszulCochainDifferential D' :=
  LinearMap.ext fun ω ↦ funext fun J ↦ by simp [sum_add_distrib]

/-- The Koszul differential is homogeneous in the family of endomorphisms. -/
theorem koszulCochainDifferential_smul {S : Type*} [Monoid S] [DistribMulAction S M]
    [SMulCommClass R S M] (r : S) :
    koszulCochainDifferential (r • D) = r • koszulCochainDifferential D :=
  LinearMap.ext fun ω ↦ funext fun J ↦ by simp [smul_sum, smul_comm r]

/-- **The Koszul differential of a commuting family squares to zero.** Only distinct members of
the family need to commute. -/
theorem koszulCochainDifferential_koszulCochainDifferential
    (hD : Pairwise fun i j ↦ Commute (D i) (D j)) (ω : Finset ι → M) :
    koszulCochainDifferential D (koszulCochainDifferential D ω) = 0 := by
  funext J
  simp only [koszulCochainDifferential_apply, map_sum, map_zsmul_unit, smul_sum, smul_smul,
    Pi.zero_apply]
  rw [sum_sigma']
  -- The terms indexed by `(j, k)` and `(k, j)` cancel.
  refine sum_involution (fun p _ ↦ ⟨p.2, p.1⟩) (fun ⟨j, k⟩ hp ↦ ?_) (fun ⟨j, k⟩ hp _ h ↦ ?_)
    (fun ⟨j, k⟩ hp ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [mem_sigma, mem_erase] at hp
    have hcomm : D j (D k (ω ((J.erase j).erase k))) = D k (D j (ω ((J.erase k).erase j))) := by
      rw [erase_right_comm]
      exact congr($((hD hp.2.1.symm).eq) _)
    dsimp only
    rw [hcomm, basisEraseSign_mul_basisEraseSign_erase hp.1 hp.2.2 hp.2.1.symm, Units.neg_smul,
      neg_add_cancel]
  · simp only [mem_sigma, mem_erase] at hp
    exact hp.2.1 (congrArg Sigma.fst h)
  · simp only [mem_sigma, mem_erase] at hp ⊢
    exact ⟨hp.2.2, hp.2.1.symm, hp.1⟩

/-- The **Koszul cocycles of degree `q`**: the cochains of degree `q` killed by the Koszul
differential. -/
noncomputable def koszulCocycles (q : ℕ) : Submodule R (Finset ι → M) :=
  koszulCochains R ι M q ⊓ LinearMap.ker (koszulCochainDifferential D)

@[simp]
theorem mem_koszulCocycles {q : ℕ} {ω : Finset ι → M} :
    ω ∈ koszulCocycles D q ↔
      ω ∈ koszulCochains R ι M q ∧ koszulCochainDifferential D ω = 0 :=
  Iff.rfl

/-- The **Koszul coboundaries of degree `q`**: the images of the cochains of degree `q - 1` under
the Koszul differential, and zero in degree `0`. -/
noncomputable def koszulCoboundaries : ℕ → Submodule R (Finset ι → M)
  | 0 => ⊥
  | q + 1 => (koszulCochains R ι M q).map (koszulCochainDifferential D)

@[simp]
theorem koszulCoboundaries_zero : koszulCoboundaries D 0 = ⊥ :=
  (rfl)

theorem koszulCoboundaries_succ (q : ℕ) :
    koszulCoboundaries D (q + 1) = (koszulCochains R ι M q).map (koszulCochainDifferential D) :=
  (rfl)

@[simp]
theorem mem_koszulCoboundaries_succ {q : ℕ} {ω : Finset ι → M} :
    ω ∈ koszulCoboundaries D (q + 1) ↔
      ∃ η ∈ koszulCochains R ι M q, koszulCochainDifferential D η = ω :=
  Iff.rfl

theorem koszulCoboundaries_le_koszulCochains (q : ℕ) :
    koszulCoboundaries D q ≤ koszulCochains R ι M q := by
  cases q with
  | zero => exact bot_le
  | succ q =>
    rintro _ ⟨ω, hω, rfl⟩
    exact koszulCochainDifferential_mem_koszulCochains D hω

/-- For a commuting family, every Koszul coboundary is a cocycle. -/
theorem koszulCoboundaries_le_koszulCocycles (hD : Pairwise fun i j ↦ Commute (D i) (D j))
    (q : ℕ) : koszulCoboundaries D q ≤ koszulCocycles D q := by
  refine le_inf (koszulCoboundaries_le_koszulCochains D q) ?_
  cases q with
  | zero => exact bot_le
  | succ q =>
    rintro _ ⟨ω, -, rfl⟩
    exact koszulCochainDifferential_koszulCochainDifferential D hD ω

/-- Composing every member of the family on the right with `E` amounts to applying `E` to the
coefficients before the Koszul differential. -/
theorem koszulCochainDifferential_mul_right (E : Module.End R M) (ω : Finset ι → M) :
    koszulCochainDifferential (fun j ↦ D j * E) ω = koszulCochainDifferential D (E ∘ ω) :=
  funext fun J ↦ by simp

/-- A linear map `f` that intertwines the families `D` and `D'` of endomorphisms, acting on the
coefficients, intertwines their Koszul differentials. -/
theorem koszulCochainDifferential_comp {N : Type*} [AddCommGroup N] [Module R N]
    {D : ι → Module.End R M} {D' : ι → Module.End R N} (f : M →ₗ[R] N)
    (hf : ∀ j, f ∘ₗ D j = D' j ∘ₗ f) (ω : Finset ι → M) :
    koszulCochainDifferential D' (f ∘ ω) = f ∘ koszulCochainDifferential D ω := by
  funext J
  simp only [Function.comp_apply, koszulCochainDifferential_apply, map_sum, map_zsmul_unit]
  exact sum_congr rfl fun j _ ↦ congrArg _ (LinearMap.congr_fun (hf j) (ω (J.erase j))).symm

/-- An endomorphism commuting with every member of the family commutes with the Koszul
differential, acting on the coefficients. -/
theorem koszulCochainDifferential_comp_of_commute {E : Module.End R M}
    (hE : ∀ j, Commute (D j) E) (ω : Finset ι → M) :
    koszulCochainDifferential D (E ∘ ω) = E ∘ koszulCochainDifferential D ω :=
  koszulCochainDifferential_comp E (fun j ↦ (hE j).eq.symm) ω

variable (R) in
/-- The **Koszul contraction** `ι_i` by the coordinate `i`, the interior product with the dual
basis vector `e_i^*`: the coefficient of `J` in `ι_i ω` is zero if `i ∈ J`, and otherwise the
coefficient of `insert i J` in `ω`, with the shuffle sign of `e_i ∧ e_J`. -/
noncomputable def koszulCochainContraction (i : ι) : Module.End R (Finset ι → M) :=
  LinearMap.pi fun J ↦
    if i ∈ J then 0 else basisEraseSign i (insert i J) • LinearMap.proj (insert i J)

@[simp]
theorem koszulCochainContraction_apply (i : ι) (ω : Finset ι → M) (J : Finset ι) :
    koszulCochainContraction R i ω J =
      if i ∈ J then 0 else basisEraseSign i (insert i J) • ω (insert i J) := by
  by_cases hi : i ∈ J <;> simp [koszulCochainContraction, hi]

/-- The Koszul contraction vanishes on index sets containing the contracted coordinate. -/
theorem koszulCochainContraction_apply_of_mem {i : ι} {J : Finset ι} (hi : i ∈ J)
    (ω : Finset ι → M) : koszulCochainContraction R i ω J = 0 := by
  simp [hi]

/-- The Koszul contraction lowers the degree of a cochain by one. -/
theorem koszulCochainContraction_mem_koszulCochains (i : ι) {q : ℕ} {ω : Finset ι → M}
    (hω : ω ∈ koszulCochains R ι M (q + 1)) :
    koszulCochainContraction R i ω ∈ koszulCochains R ι M q := by
  rw [mem_koszulCochains] at hω ⊢
  intro J hJ
  rw [koszulCochainContraction_apply]
  split_ifs with hi
  · rfl
  · rw [hω _ (by rw [card_insert_of_notMem hi]; omega), smul_zero]

/-- The Koszul contraction kills the cochains of degree zero. -/
theorem koszulCochainContraction_eq_zero_of_mem_koszulCochains_zero (i : ι)
    {ω : Finset ι → M} (hω : ω ∈ koszulCochains R ι M 0) :
    koszulCochainContraction R i ω = 0 := by
  funext J
  rw [koszulCochainContraction_apply]
  split_ifs with hi
  · rfl
  · rw [mem_koszulCochains.mp hω _ (by simp), smul_zero, Pi.zero_apply]

/-- The Koszul contraction commutes with every linear map applied to the coefficients. -/
theorem koszulCochainContraction_comp {N : Type*} [AddCommGroup N] [Module R N]
    (i : ι) (f : M →ₗ[R] N) (ω : Finset ι → M) :
    koszulCochainContraction R i (f ∘ ω) = f ∘ koszulCochainContraction R i ω := by
  funext J
  by_cases hi : i ∈ J <;> simp [hi]

/-- **Cartan's homotopy formula for the Koszul complex**: `d ∘ ι_i + ι_i ∘ d` applies `D i` to
every coefficient. This identity holds for any family; when the `D j` commute pairwise, it makes
the Koszul contraction a null-homotopy of the chain endomorphism of the Koszul complex given by
`D i`. -/
theorem koszulCochainDifferential_koszulCochainContraction_add (i : ι) (ω : Finset ι → M) :
    koszulCochainDifferential D (koszulCochainContraction R i ω) +
      koszulCochainContraction R i (koszulCochainDifferential D ω) = D i ∘ ω := by
  funext J
  simp only [Pi.add_apply, Function.comp_apply, koszulCochainDifferential_apply,
    koszulCochainContraction_apply]
  by_cases hi : i ∈ J
  · -- Only the term `j = i` of the differential survives the contraction.
    rw [sum_eq_single i (fun j _ hji ↦ by simp [hi, Ne.symm hji]) (absurd hi)]
    simp [hi, insert_erase hi, smul_smul, Int.units_mul_self]
  · -- The term `j = i` of the contracted differential gives `D i (ω J)`; the others cancel in
    -- pairs against the terms of the differential of the contraction.
    rw [sum_insert hi, erase_insert hi]
    have hpair (j : ι) (hj : j ∈ J) :
        basisEraseSign j J • D j (if i ∈ J.erase j then 0 else
          basisEraseSign i (insert i (J.erase j)) • ω (insert i (J.erase j))) +
        basisEraseSign i (insert i J) •
          basisEraseSign j (insert i J) • D j (ω ((insert i J).erase j)) = 0 := by
      have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
      have hsign := basisEraseSign_erase_mul_basisEraseSign_erase (mem_insert_of_mem hj)
        (mem_insert_self i J) hji
      rw [erase_insert hi] at hsign
      simp only [mem_erase, hi, and_false, ite_false, ← erase_insert_of_ne hji.symm,
        map_zsmul_unit, smul_smul, hsign, Units.neg_smul, neg_add_cancel]
    simp only [hi, ite_false, smul_add, smul_smul, Int.units_mul_self, one_smul, smul_sum]
    rw [add_left_comm, ← sum_add_distrib, sum_eq_zero fun j hj ↦ by
      simpa only [smul_smul] using hpair j hj, add_zero]

/-- **Cartan's formula for a cocycle**: if `d ω = 0`, then `d (ι_i ω)` applies `D i` to every
coefficient of `ω`. -/
theorem koszulCochainDifferential_koszulCochainContraction_of_eq_zero (i : ι)
    {ω : Finset ι → M} (hω : koszulCochainDifferential D ω = 0) :
    koszulCochainDifferential D (koszulCochainContraction R i ω) = D i ∘ ω := by
  simpa [hω] using koszulCochainDifferential_koszulCochainContraction_add D i ω

/-- Applying `D i` to the coefficients of a cocycle gives a coboundary. When the `D j` commute
pairwise, so that Koszul cohomology is defined, this says that `D i` annihilates it. -/
theorem comp_mem_koszulCoboundaries_of_mem_koszulCocycles (i : ι) {q : ℕ} {ω : Finset ι → M}
    (hω : ω ∈ koszulCocycles D q) : D i ∘ ω ∈ koszulCoboundaries D q := by
  rw [← koszulCochainDifferential_koszulCochainContraction_of_eq_zero D i hω.2]
  cases q with
  | zero =>
    rw [koszulCochainContraction_eq_zero_of_mem_koszulCochains_zero i hω.1, map_zero]
    exact zero_mem _
  | succ q => exact ⟨_, koszulCochainContraction_mem_koszulCochains i hω.1, rfl⟩

section Fintype

variable [Fintype ι]

/-- In the top degree every cochain is a cocycle. -/
theorem koszulCocycles_card : koszulCocycles D (Fintype.card ι) =
    koszulCochains R ι M (Fintype.card ι) := by
  refine inf_eq_left.mpr fun ω hω ↦ ?_
  have h := koszulCochainDifferential_mem_koszulCochains D hω
  rw [koszulCochains_eq_bot (Nat.lt_succ_self _), Submodule.mem_bot] at h
  exact h

/-- **The top-degree Koszul coboundaries**: their coefficients on the full index set are exactly
the elements of `∑ᵢ range (D i)`. -/
theorem map_koszulCoboundaries_card :
    (koszulCoboundaries D (Fintype.card ι)).map (LinearMap.proj (univ : Finset ι)) =
      ⨆ i, LinearMap.range (D i) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Fintype.card_eq_zero]
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card ι = q + 1 :=
    Nat.exists_eq_add_one_of_ne_zero Fintype.card_ne_zero
  rw [hq, koszulCoboundaries_succ]
  refine le_antisymm ?_ (iSup_le fun j ↦ ?_)
  · rintro _ ⟨_, ⟨ω, -, rfl⟩, rfl⟩
    rw [LinearMap.proj_apply, koszulCochainDifferential_apply]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [← map_zsmul_unit]
    exact Submodule.mem_iSup_of_mem j (LinearMap.mem_range_self _ _)
  · rintro _ ⟨m, rfl⟩
    have hω : Pi.single (univ.erase j) (basisEraseSign j univ • m) ∈ koszulCochains R ι M q :=
      mem_koszulCochains.mpr fun J hJ ↦ Pi.single_eq_of_ne (fun h ↦ hJ (by
        rw [h, card_erase_of_mem (mem_univ j), card_univ, hq, Nat.add_sub_cancel])) _
    refine ⟨_, ⟨_, hω, rfl⟩, ?_⟩
    rw [LinearMap.proj_apply, koszulCochainDifferential_apply,
      sum_eq_single j (fun k _ hkj ↦ ?_) (fun h ↦ (h (mem_univ j)).elim)]
    · rw [Pi.single_eq_same, map_zsmul_unit, smul_smul, Int.units_mul_self, one_smul]
    · rw [Pi.single_eq_of_ne (fun h ↦ hkj ((erase_inj _ (mem_univ k)).mp h)), map_zero,
        smul_zero]

/-- A top-degree cocycle is determined by its coefficient on the full index set. -/
noncomputable def koszulCocyclesCardEquiv :
    koszulCocycles D (Fintype.card ι) ≃ₗ[R] M where
  toFun ω := ω.val univ
  invFun m := ⟨Pi.single univ m, by
    rw [koszulCocycles_card]
    exact mem_koszulCochains.mpr fun J hJ ↦
      Pi.single_eq_of_ne (fun h ↦ hJ (by rw [h, card_univ])) _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ω := by
    obtain ⟨ω, hω⟩ := ω
    rw [koszulCocycles_card] at hω
    refine Subtype.ext (funext fun J ↦ ?_)
    dsimp only
    by_cases hJ : J = univ
    · subst hJ
      exact Pi.single_eq_same _ _
    · rw [Pi.single_eq_of_ne hJ,
        mem_koszulCochains.mp hω J fun h ↦ hJ (card_eq_iff_eq_univ J |>.mp h)]
  right_inv m := Pi.single_eq_same _ _

@[simp]
theorem koszulCocyclesCardEquiv_apply (ω : koszulCocycles D (Fintype.card ι)) :
    koszulCocyclesCardEquiv D ω = ω.val univ :=
  (rfl)

@[simp]
theorem koszulCocyclesCardEquiv_symm_apply_coe (m : M) :
    ((koszulCocyclesCardEquiv D).symm m : Finset ι → M) = Pi.single univ m :=
  (rfl)

end Fintype

end Semiring

section Ring

variable {R ι M : Type*} [Ring R] [AddCommGroup M] [Module R M] [LinearOrder ι]
  (D : ι → Module.End R M)

/-- **The Koszul differential respects coefficientwise conditions.** If, for every `j ∈ J`, the
endomorphism `D j` maps the submodule `P (J.erase j)` into `Q J`, then the Koszul differential
maps a cochain whose coefficient on every `I` lies in `P I` to one whose coefficient on every `J`
lies in `Q J`. This is how a filtration of the coefficients compatible with the `D j` passes to
the Koszul complex. -/
theorem koszulCochainDifferential_mem_pi {P Q : Finset ι → Submodule R M}
    (hD : ∀ J, ∀ j ∈ J, ∀ x ∈ P (J.erase j), D j x ∈ Q J) {ω : Finset ι → M}
    (hω : ω ∈ Submodule.pi Set.univ P) :
    koszulCochainDifferential D ω ∈ Submodule.pi Set.univ Q := by
  rw [Submodule.mem_pi] at hω ⊢
  intro J _
  rw [koszulCochainDifferential_apply]
  refine sum_mem fun j hj ↦ ?_
  rw [Units.smul_def]
  exact zsmul_mem (hD J j hj _ (hω _ trivial)) _

variable [Fintype ι]

/-- **The top Koszul cohomology is the cokernel of the family**: for a finite index type, the
quotient of the top-degree cocycles by the coboundaries is `M ⧸ ∑ᵢ range (D i)`, through the
coefficient on the full index set. No commutation hypothesis is needed. -/
noncomputable def koszulTopCohomologyEquiv :
    (koszulCocycles D (Fintype.card ι) ⧸ (koszulCoboundaries D (Fintype.card ι)).comap
        (koszulCocycles D (Fintype.card ι)).subtype) ≃ₗ[R]
      M ⧸ ⨆ i, LinearMap.range (D i) :=
  Submodule.Quotient.equiv _ _ (koszulCocyclesCardEquiv D) <| by
    rw [← map_koszulCoboundaries_card D]
    ext m
    constructor
    · rintro ⟨ω, hω, rfl⟩
      exact ⟨ω.val, hω, rfl⟩
    · rintro ⟨ω, hω, rfl⟩
      have hc : ω ∈ koszulCocycles D (Fintype.card ι) := by
        rw [koszulCocycles_card]
        exact koszulCoboundaries_le_koszulCochains D _ hω
      exact ⟨⟨ω, hc⟩, hω, rfl⟩

@[simp]
theorem koszulTopCohomologyEquiv_mk (ω : koszulCocycles D (Fintype.card ι)) :
    koszulTopCohomologyEquiv D (Submodule.Quotient.mk ω) = Submodule.Quotient.mk (ω.val univ) :=
  (rfl)

@[simp]
theorem koszulTopCohomologyEquiv_symm_mk (m : M) :
    (koszulTopCohomologyEquiv D).symm (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk ((koszulCocyclesCardEquiv D).symm m) :=
  (rfl)

end Ring

end TauCeti
