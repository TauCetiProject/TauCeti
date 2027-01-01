/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Multiset.Fintype
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import TauCeti.RingTheory.Isocrystal.DecentBasis
import TauCeti.Algebra.BigOperators.Group.Finset.Defs
import TauCeti.Algebra.GroupWithZero.Pi
import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.Logic.Equiv.Fin.Rotate
import TauCeti.RingTheory.DiscreteValuationRing.Valuation
import TauCeti.RingTheory.Isocrystal.DecentBasis.Classification
import TauCeti.RingTheory.Isocrystal.DecentBasis.Existence
import TauCeti.RingTheory.Isocrystal.SlopeSpace.Basic
import TauCeti.RingTheory.LocalRing.Frobenius.Lift

/-!
# The Dieudonné–Manin decomposition into standard blocks

Let `L` be a field with a ring endomorphism `σ`, and let `π ∈ L`. For a rational number `q = s / r`
in lowest terms with `r > 0`, the block `D(s, r)` has a basis `e_0, …, e_(r-1)` which its
`σ`-semilinear Frobenius permutes cyclically, up to a factor `π ^ s` at the wraparound
`e_(r-1) ↦ π ^ s • e_0`. This file studies the `σ`-semilinear maps `Φ : V → V` which are finite
direct sums of such blocks. They are described by the multiset `S` of the slopes of the blocks:
`Φ.HasBlockSlopes π S` says that `V` has a basis made of one cycle for each element of `S`.

A block of slope `q` contributes `q.den` Newton slopes equal to `q`. So the *block slopes* `S` and
the Newton slopes (`LinearMap.HasNewtonSlopes`) determine each other: the multiplicity of `q` as a
Newton slope is `q.den` times its multiplicity in `S`. This holds, and `S` is unique, if `σ` fixes
`π ≠ 0` and preserves a valuation `v` with `v π ≠ 1`.

Conversely, suppose that `Φ` has Newton slopes, that `π` is a uniformizer, fixed by `σ`, of a
discrete valuation which `σ` preserves, and that `σ` has elements of every minimal period. Then the
multiplicity of `q` among the Newton slopes is divisible by `q.den`
(`LinearMap.HasNewtonSlopes.den_dvd_card_filter`), which leaves room for a sum of blocks with the
same Newton slopes as `Φ`. Maps with the same Newton slopes are isomorphic
(`LinearMap.HasNewtonSlopes.exists_linearEquiv`), so `Φ` is this sum of blocks.

Over the fraction field of a complete discrete valuation ring with algebraically closed residue
field, with `σ` a lift of a positive power of Frobenius which fixes the uniformizer `π`, Newton
slopes always exist. This gives the **Dieudonné–Manin classification**
(`LinearMap.existsUnique_hasBlockSlopes`): every injective `σ`-semilinear endomorphism of a
finite-dimensional space is a direct sum of blocks `D(s, r)` with `s` and `r` coprime, and the
multiset of their slopes is unique.

## Main definitions

* `LinearMap.HasBlockSlopes Φ π S`: `Φ` is a direct sum of coprime blocks with multiset of slopes
  `S`.

## Main results

* `LinearMap.HasBlockSlopes.of_semilinearEquiv`: block slopes are transported by isomorphisms of the
  base fields.
* `LinearMap.HasBlockSlopes.finiteDimensional`, `LinearMap.HasBlockSlopes.injective`: a direct sum
  of blocks acts on a finite-dimensional space, and it is injective if `π ≠ 0`.
* `LinearMap.hasBlockSlopes_map_div_iff`: the blocks may be given by any finite family of coprime
  pairs `(s i, r i)` with `r i > 0`.
* `LinearMap.HasBlockSlopes.of_zero`: block slopes of an injective map with respect to `0` are block
  slopes with respect to every `π`.
* `LinearMap.hasBlockSlopes_sum_of_basis`: the blocks may be given by a finite family of multisets
  of slopes.
* `LinearMap.HasBlockSlopes.piMap`, `LinearMap.HasBlockSlopes.of_isInternal`: the block slopes of a
  finite direct sum are the sum of the multisets of block slopes.
* `LinearMap.HasBlockSlopes.exists_basis_fin`: a block diagonal matrix, with one part for each
  block.
* `LinearMap.hasBlockSlopes_standardBlockFrobenius`: for coprime `s` and `r > 0`, the standard block
  `D(s, r)` (`TauCeti.standardBlockFrobenius`) has the single block slope `s / r`.
* `LinearMap.HasBlockSlopes.hasNewtonSlopes`: if `σ` fixes `π`, the Newton slopes of a direct sum of
  blocks.
* `LinearMap.HasBlockSlopes.exists_basis_perm_zpow`: a basis which the map permutes up to powers of
  `π`, with exponents which are not of the opposite sign to the Newton slopes.
* `LinearMap.HasBlockSlopes.card_filter_eq`, `LinearMap.HasBlockSlopes.unique`,
  `LinearMap.HasBlockSlopes.exists_linearEquiv_iff`: suppose that `σ` fixes `π ≠ 0` and preserves a
  valuation `v` with `v π ≠ 1`. Then the multiplicity of `q` among the Newton slopes is `q.den`
  times its multiplicity among the block slopes (so the number of blocks is given by
  `LinearMap.HasBlockSlopes.sum_inv_den_eq_card`), the multiset of block slopes is determined by
  `Φ`, and direct sums of blocks are isomorphic exactly when they have the same block slopes.
* `TauCeti.exists_hasBlockSlopes`: every finite multiset of rational numbers is the multiset of
  block slopes of some `σ`-semilinear map.
* `LinearMap.HasNewtonSlopes.exists_hasBlockSlopes`: if `σ` fixes `π ≠ 0` and has elements of every
  minimal period, a map with Newton slopes, in which the multiplicity of each `q` is divisible by
  `q.den`, is a direct sum of blocks.
* `LinearMap.existsUnique_hasBlockSlopes`: the Dieudonné–Manin classification over a complete
  discrete valuation ring.
* `LinearMap.HasBlockSlopes.ncard_ne_bot_le_card`: over such a ring, a decomposition into stable
  subspaces has at most as many nonzero summands as there are blocks.

The cases of the fraction field of the Witt vectors, of `k((X))`, and of the completed maximal
unramified extension of a nonarchimedean local field are in
`TauCeti.RingTheory.Isocrystal.DecentBasis.WittVector`,
`TauCeti.RingTheory.Isocrystal.DecentBasis.LaurentSeries` and
`TauCeti.RingTheory.Isocrystal.DecentBasis.LocalField`.

## References

* M. Demazure, *Lectures on p-divisible groups*, Lecture Notes in Math. 302, Springer, 1972,
  Chapter IV.
* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §§3–4.
* J. Lurie, *Lecture 26: Isocrystals*, Math 205 notes, Theorem 6.
-/

public section

open Finset Function IsLocalRing Module

namespace LinearMap

variable {L V W : Type*} [Field L] [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W]
  {σ : L →+* L} {Φ : V →ₛₗ[σ] V} {Ψ : W →ₛₗ[σ] W} {π : L} {S T : Multiset ℚ}

/-- The `σ`-semilinear map `Φ` is a direct sum of coprime blocks with multiset of slopes `S`: the
space has a basis `e` consisting of a cycle `e_(q,0), …, e_(q,r-1)` for each element `q = s / r` of
`S`, counted with multiplicity and written in lowest terms, such that `Φ` moves each vector of a
cycle to the next one, times `π ^ s` at the wraparound. -/
def HasBlockSlopes (Φ : V →ₛₗ[σ] V) (π : L) (S : Multiset ℚ) : Prop :=
  ∃ e : Basis (Σ q : S, Fin (q : ℚ).den) L V, ∀ q j, Φ (e ⟨q, j⟩) =
    (if (j : ℕ) + 1 = (q : ℚ).den then π ^ (q : ℚ).num else 1) • e ⟨q, finRotate _ j⟩

/-- Characterization of `LinearMap.HasBlockSlopes` by a basis of cycles. -/
theorem hasBlockSlopes_iff : Φ.HasBlockSlopes π S ↔
    ∃ e : Basis (Σ q : S, Fin (q : ℚ).den) L V, ∀ q j, Φ (e ⟨q, j⟩) =
      (if (j : ℕ) + 1 = (q : ℚ).den then π ^ (q : ℚ).num else 1) • e ⟨q, finRotate _ j⟩ :=
  Iff.rfl

/-- Block slopes are transported by an isomorphism of the base fields: if `g` is semilinear over
`τ : L → L'` and intertwines `Φ` and `Ψ`, block slopes of `Φ` with respect to `π` are block slopes
of `Ψ` with respect to `τ π`. -/
theorem HasBlockSlopes.of_semilinearEquiv {L' W : Type*} [Field L'] [AddCommGroup W] [Module L' W]
    {σ' : L' →+* L'} {τ : L →+* L'} {τ' : L' →+* L} [RingHomInvPair τ τ'] [RingHomInvPair τ' τ]
    {Ψ : W →ₛₗ[σ'] W} (h : Φ.HasBlockSlopes π S) (g : V ≃ₛₗ[τ] W)
    (hg : ∀ x, g (Φ x) = Ψ (g x)) : Ψ.HasBlockSlopes (τ π) S := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.mapₛₗ g, fun q j => ?_⟩
  simp only [Basis.mapₛₗ_apply, ← hg, he, map_smulₛₗ, apply_ite τ, map_zpow₀, map_one]

/-- Block slopes are invariant under isomorphisms of semilinear maps. -/
theorem HasBlockSlopes.of_linearEquiv (h : Φ.HasBlockSlopes π S) (g : V ≃ₗ[L] W)
    (hg : ∀ x, g (Φ x) = Ψ (g x)) : Ψ.HasBlockSlopes π S :=
  h.of_semilinearEquiv g hg

/-- Two semilinear maps with the same block slopes are isomorphic. -/
theorem HasBlockSlopes.exists_linearEquiv (hΦ : Φ.HasBlockSlopes π S)
    (hΨ : Ψ.HasBlockSlopes π S) : ∃ g : V ≃ₗ[L] W, ∀ x, g (Φ x) = Ψ (g x) := by
  obtain ⟨e, he⟩ := hΦ
  obtain ⟨f, hf⟩ := hΨ
  let g := e.equiv f (Equiv.refl _)
  have hg (x) : g (e x) = f x := e.equiv_apply ..
  have h : g.toLinearMap.comp Φ = Ψ.comp g.toLinearMap := e.ext fun ⟨q, j⟩ => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he, hf, hg, map_smul]
  exact ⟨g, LinearMap.congr_fun h⟩

/-- A semilinear map is isomorphic to a given one with block slopes `S` exactly when it has block
slopes `S`. -/
theorem HasBlockSlopes.exists_linearEquiv_iff_hasBlockSlopes (hΨ : Ψ.HasBlockSlopes π S) :
    (∃ g : V ≃ₗ[L] W, ∀ x, g (Φ x) = Ψ (g x)) ↔ Φ.HasBlockSlopes π S :=
  ⟨fun ⟨g, hg⟩ => hΨ.of_linearEquiv g.symm fun x => by
    rw [g.symm_apply_eq, hg, g.apply_symm_apply], fun h => h.exists_linearEquiv hΨ⟩

/-- The dimension of a direct sum of blocks is the sum of the denominators of the slopes. -/
theorem HasBlockSlopes.finrank_eq (h : Φ.HasBlockSlopes π S) :
    finrank L V = (S.map Rat.den).sum := by
  obtain ⟨e, -⟩ := h
  rw [finrank_eq_card_basis e, Fintype.card_sigma, ← Multiset.map_univ S,
    ← Finset.sum_eq_multiset_sum]
  simp only [Fintype.card_fin]

/-- A map with block slopes acts on a finite-dimensional space. -/
theorem HasBlockSlopes.finiteDimensional (h : Φ.HasBlockSlopes π S) : FiniteDimensional L V :=
  .of_basis (hasBlockSlopes_iff.1 h).choose

/-- A map with block slopes with respect to `π ≠ 0` is injective. -/
theorem HasBlockSlopes.injective (h : Φ.HasBlockSlopes π S) (hπ : π ≠ 0) : Injective Φ := by
  obtain ⟨e, he⟩ := hasBlockSlopes_iff.1 h
  refine (injective_iff_map_eq_zero Φ).2 fun x hx ↦ e.ext_elem fun i ↦ ?_
  have hi := repr_apply_of_forall_apply_eq_smul (b := e)
    (b' := e.reindex (Equiv.sigmaCongrRight fun q : S ↦ finRotate (q : ℚ).den).symm)
    (fun i ↦ by rw [e.reindex_apply]; exact he i.1 i.2) x i
  rw [hx, map_zero, zero_apply, eq_comm, mul_eq_zero, map_eq_zero] at hi
  rw [map_zero, zero_apply]
  refine hi.resolve_right ?_
  split_ifs
  exacts [zpow_ne_zero _ hπ, one_ne_zero]

/-- **Blocks indexed by a finite type.** For a finite family of coprime pairs `(s i, r i)` with
`r i > 0`, the map `Φ` has block slopes `s i / r i` exactly when the space has a basis of cycles of
lengths `r i` with factors `π ^ s i` at the wraparounds. -/
theorem hasBlockSlopes_map_div_iff {I : Type*} [Fintype I] {s : I → ℤ} {r : I → ℕ}
    (hr : ∀ i, 0 < r i) (hsr : ∀ i, (s i).natAbs.Coprime (r i)) :
    Φ.HasBlockSlopes π (univ.val.map fun i => (s i : ℚ) / r i) ↔
      ∃ e : Basis (Σ i, Fin (r i)) L V, ∀ i j, Φ (e ⟨i, j⟩) =
        (if (j : ℕ) + 1 = r i then π ^ s i else 1) • e ⟨i, finRotate _ j⟩ := by
  set S : Multiset ℚ := univ.val.map fun i => (s i : ℚ) / r i with hS
  -- `ε` matches the elements of `S` with the blocks, and `E` the vectors of the two bases
  obtain ⟨ε, hε⟩ := exists_equiv_of_map_univ_eq ((Multiset.map_univ_coe S).trans hS)
  have hq (q : S) : ((s (ε q) : ℤ) : ℚ) / ((r (ε q) : ℤ) : ℚ) = q := by
    simpa only [Function.comp_apply, Int.cast_natCast] using congrFun hε q
  have hpos (q : S) : (0 : ℤ) < r (ε q) := by exact_mod_cast hr _
  have hcop (q : S) : (s (ε q)).natAbs.Coprime (r (ε q) : ℤ).natAbs := by
    simpa only [Int.natAbs_natCast] using hsr (ε q)
  have hden (q : S) : (q : ℚ).den = r (ε q) := by
    exact_mod_cast hq q ▸ Rat.den_div_eq_of_coprime (hpos q) (hcop q)
  have hnum (q : S) : (q : ℚ).num = s (ε q) :=
    hq q ▸ Rat.num_div_eq_of_coprime (hpos q) (hcop q)
  let E : (Σ q : S, Fin (q : ℚ).den) ≃ Σ i, Fin (r i) :=
    Equiv.sigmaCongr ε fun q => finCongr (hden q)
  have hE (q : S) (j) : E ⟨q, j⟩ = ⟨ε q, finCongr (hden q) j⟩ := by
    simp [E, Equiv.sigmaCongr]
  have key (F : (Σ i, Fin (r i)) → V) :
      (∀ q j, Φ (F (E ⟨q, j⟩)) =
        (if (j : ℕ) + 1 = (q : ℚ).den then π ^ (q : ℚ).num else 1) • F (E ⟨q, finRotate _ j⟩)) ↔
      ∀ i j, Φ (F ⟨i, j⟩) =
        (if (j : ℕ) + 1 = r i then π ^ s i else 1) • F ⟨i, finRotate _ j⟩ := by
    rw [← ε.forall_congr_right]
    refine forall_congr' fun q => ?_
    rw [← (finCongr (hden q)).forall_congr_right]
    refine forall_congr' fun j => ?_
    rw [hE, hE, Fin.finCongr_finRotate, hnum]
    simp only [finCongr_apply, Fin.val_cast, hden]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e.reindex E, (key _).1 fun q j => by
      simpa only [Basis.reindex_apply, Equiv.symm_apply_apply] using he q j⟩
  · rintro ⟨e, he⟩
    exact ⟨e.reindex E.symm, fun q j => by
      simpa only [Basis.reindex_apply, Equiv.symm_symm] using (key e).2 he q j⟩

/-- A semilinear map is the empty sum of blocks exactly when the space is zero. -/
@[simp]
theorem hasBlockSlopes_zero_iff : Φ.HasBlockSlopes π 0 ↔ Subsingleton V := by
  refine ⟨fun ⟨e, _⟩ => e.repr.toEquiv.subsingleton, fun _ => ⟨Basis.empty V, fun q => ?_⟩⟩
  exact isEmptyElim q

/-- If an injective map has block slopes `S` with respect to `0`, then it has block slopes `S` with
respect to every `π`. -/
theorem HasBlockSlopes.of_zero (hΦ : Injective Φ) (h : Φ.HasBlockSlopes 0 S) (π : L) :
    Φ.HasBlockSlopes π S := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun q j => ?_⟩
  have h0 := (map_ne_zero_iff Φ hΦ).2 (e.ne_zero ⟨q, j⟩)
  rw [he] at h0 ⊢
  split_ifs at h0 ⊢
  · -- The factor `0 ^ q.num` at the wraparound is nonzero, so `q.num = 0`.
    have hq : (q : ℚ).num = 0 := by_contra fun hq => h0 (by rw [zero_zpow _ hq, zero_smul])
    rw [hq, zpow_zero, zpow_zero]
  · rfl

/-- **Blocks indexed by a finite family of multisets.** If the space has a basis which consists of
a cycle for each `j` and each element of the multiset `S j`, then `Φ` has block slopes
`∑ j, S j`. -/
theorem hasBlockSlopes_sum_of_basis {J : Type*} [Fintype J] {S : J → Multiset ℚ}
    (e : Basis (Σ j, Σ q : S j, Fin (q : ℚ).den) L V) (he : ∀ j q i, Φ (e ⟨j, q, i⟩) =
      (if (i : ℕ) + 1 = (q : ℚ).den then π ^ (q : ℚ).num else 1) • e ⟨j, q, finRotate _ i⟩) :
    Φ.HasBlockSlopes π (∑ j, S j) := by
  have hsum (T : Multiset ℚ) : ∑ q : T, ({(q : ℚ)} : Multiset ℚ) = T := by
    rw [Finset.sum_multiset_map_singleton, Multiset.map_univ_coe]
  have hS : univ.val.map (fun x : Σ j, S j => ((x.2 : ℚ).num : ℚ) / (x.2 : ℚ).den) =
      ∑ j, S j := by
    simp only [Rat.num_div_den]
    rw [← Finset.sum_multiset_map_singleton, Fintype.sum_sigma]
    exact sum_congr rfl fun j _ => hsum (S j)
  let E := (Equiv.sigmaAssoc fun j (q : S j) => Fin (q : ℚ).den).symm
  have hE (j) (q : S j) (i) : E.symm ⟨⟨j, q⟩, i⟩ = ⟨j, q, i⟩ := by simp [E, Equiv.sigmaAssoc]
  rw [← hS]
  refine (hasBlockSlopes_map_div_iff (s := fun x : Σ j, S j => (x.2 : ℚ).num)
    (r := fun x => (x.2 : ℚ).den) (fun x => (x.2 : ℚ).den_pos) fun x => (x.2 : ℚ).reduced).2
      ⟨e.reindex E, fun ⟨j, q⟩ i => ?_⟩
  rw [Basis.reindex_apply, Basis.reindex_apply, hE, hE, he]

/-- **Block slopes of a direct sum.** If `Ψ` acts on a finite product `∏ j, V j` coordinatewise by
maps `Φ j` with block slopes `S j`, then `Ψ` has block slopes `∑ j, S j`. -/
theorem HasBlockSlopes.piMap {J : Type*} [Fintype J] {V : J → Type*} [∀ j, AddCommGroup (V j)]
    [∀ j, Module L (V j)] {Φ : ∀ j, V j →ₛₗ[σ] V j} {Ψ : (∀ j, V j) →ₛₗ[σ] (∀ j, V j)}
    (hΨ : ∀ x j, Ψ x j = Φ j (x j)) {S : J → Multiset ℚ}
    (h : ∀ j, (Φ j).HasBlockSlopes π (S j)) : Ψ.HasBlockSlopes π (∑ j, S j) := by
  classical
  choose e he using h
  refine hasBlockSlopes_sum_of_basis (Pi.basis e) fun j q i => ?_
  rw [Pi.basis_apply, Pi.basis_apply]
  ext1 k
  rw [hΨ, Pi.apply_single (fun j => Φ j) fun j => map_zero _, he, ← Pi.single_smul]

/-- The block slopes of a finite internal direct sum of `Φ`-stable subspaces are the sum of the
multisets of block slopes of the summands. -/
theorem HasBlockSlopes.of_isInternal {J : Type*} [Fintype J] [DecidableEq J] {W : J → Submodule L V}
    (hW : DirectSum.IsInternal W) (hΦ : ∀ j, ∀ v ∈ W j, Φ v ∈ W j) {S : J → Multiset ℚ}
    (h : ∀ j, (Φ.restrict (hΦ j)).HasBlockSlopes π (S j)) : Φ.HasBlockSlopes π (∑ j, S j) := by
  choose e he using h
  refine hasBlockSlopes_sum_of_basis (hW.collectedBasis e) fun j q i ↦ ?_
  rw [hW.collectedBasis_coe, ← LinearMap.coe_restrict_apply (hΦ j), he, Submodule.coe_smul]

/-- **The block diagonal form.** If `Φ` has the multiset `S` of block slopes, then in a suitable
basis indexed by `Fin n` the matrix of `Φ` is block diagonal, for a partition of `Fin n` into
nonempty parts indexed by `S`. -/
theorem HasBlockSlopes.exists_basis_fin {S : Multiset ℚ} {n : ℕ} (h : Φ.HasBlockSlopes π S)
    (hn : finrank L V = n) : ∃ (e : Basis (Fin n) L V) (p : Fin n → S.ToType),
      Function.Surjective p ∧ ∀ i j, p i ≠ p j → e.repr (Φ (e j)) i = 0 := by
  classical
  obtain ⟨e, he⟩ := hasBlockSlopes_iff.1 h
  let r := Fintype.equivFinOfCardEq ((finrank_eq_card_basis e).symm.trans hn)
  refine ⟨e.reindex r, fun i ↦ (r.symm i).1, fun q ↦
    ⟨r ⟨q, ⟨0, (q : ℚ).den_pos⟩⟩, by simp⟩, fun i j hij ↦ ?_⟩
  obtain ⟨⟨q, k⟩, rfl⟩ := r.surjective j
  obtain ⟨⟨q', k'⟩, rfl⟩ := r.surjective i
  simp only [Equiv.symm_apply_apply] at hij
  have hne : (⟨q', k'⟩ : Σ q : S, Fin (q : ℚ).den) ≠ ⟨q, finRotate _ k⟩ :=
    fun h ↦ hij (congrArg Sigma.fst h)
  have h0 : e.repr (Φ (e ⟨q, k⟩)) ⟨q', k'⟩ = 0 := by
    rw [he, map_smul, smul_apply, e.repr_self, Finsupp.single_eq_of_ne hne, smul_zero]
  simpa using h0

/-- For coprime `s` and `r` with `r > 0`, the standard block `D(s, r)` has the block slope `s / r`,
once. -/
theorem hasBlockSlopes_standardBlockFrobenius {σ : L ≃+* L} {s : ℤ} {r : ℕ} (hr : 0 < r)
    (hsr : s.natAbs.Coprime r) :
    (TauCeti.standardBlockFrobenius σ π s r).HasBlockSlopes π {(s : ℚ) / r} := by
  have h := (hasBlockSlopes_map_div_iff (Φ := TauCeti.standardBlockFrobenius σ π s r) (π := π)
    (I := Unit) (s := fun _ => s) (r := fun _ => r) (fun _ => hr) fun _ => hsr).2
    ⟨(Pi.basisFun L (Fin r)).reindex (Equiv.uniqueSigma fun _ : Unit => Fin r).symm, fun i j => ?_⟩
  · simpa using h
  · simp only [Basis.reindex_apply, Equiv.symm_symm, Equiv.uniqueSigma_apply, Pi.basisFun_apply]
    rw [TauCeti.standardBlockFrobenius_single, map_one, mul_one, Pi.smul_single_one]

/-- A block decomposition gives a basis on which the denominator of each slope is already
a period for the corresponding vector. -/
theorem HasBlockSlopes.exists_basis_iterate_den (h : Φ.HasBlockSlopes π S) (hσπ : σ π = π) :
    ∃ e : Basis (Σ q : S, Fin (q : ℚ).den) L V, ∀ i,
      Φ^[(i.1 : ℚ).den] (e i) = π ^ (i.1 : ℚ).num • e i := by
  obtain ⟨e, he⟩ := hasBlockSlopes_iff.mp h
  exact ⟨e, fun ⟨q, j⟩ => TauCeti.iterate_apply_eq_smul_of_finRotate Φ
    (v := fun j => e ⟨q, j⟩) (by rw [map_zpow₀, hσπ]) (he q) j⟩

/-- **The Newton slopes of a direct sum of blocks.** If `σ` fixes `π`, each basis vector of a block
of slope `q` contributes the Newton slope `q`. -/
theorem HasBlockSlopes.hasNewtonSlopes (hσπ : σ π = π) (h : Φ.HasBlockSlopes π S) :
    Φ.HasNewtonSlopes π fun x : Σ q : S, Fin (q : ℚ).den => (x.1 : ℚ) := by
  obtain ⟨e, he⟩ := h.exists_basis_iterate_den hσπ
  simpa only [Rat.num_div_den] using
    hasNewtonSlopes_of_forall_iterate_eq hσπ e (fun _ => Rat.den_pos _) he

/-- **Newton slopes and block slopes.** Let `σ` fix `π ≠ 0` and preserve a valuation `v` with
`v π ≠ 1`. If `Φ` has block slopes `S`, then the multiplicity of `q` in any tuple of Newton slopes
of `Φ` is `q.den` times its multiplicity in `S`. -/
theorem HasBlockSlopes.card_filter_eq {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation L Γ₀} (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1) (hσπ : σ π = π)
    (h : Φ.HasBlockSlopes π S) {κ : Type*} [Fintype κ] {t : κ → ℚ} (ht : Φ.HasNewtonSlopes π t)
    (q : ℚ) : #{j | t j = q} = q.den * S.count q := by
  rw [ht.card_filter_eq hv hπ hvπ (h.hasNewtonSlopes hσπ), ← occCount_eq_card_filter,
    occCount_sigma_fst (f := fun a : S => (a : ℚ)) fun a ha => by rw [Nat.card_fin, ha],
    occCount_multiset_coe]

/-- Let `q` be a rational number. The sequence of `q.den` exponents that are `q.num` at the end and
`0` elsewhere has the same sum as the constant sequence `q`. -/
private theorem sum_ite_num_eq (q : ℚ) :
    ∑ i : Fin q.den, ((if (i : ℕ) + 1 = q.den then q.num else 0 : ℤ) : ℚ) =
      ∑ _i : Fin q.den, q := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero q.den_ne_zero
  rw [Fin.sum_const, nsmul_eq_mul, Rat.den_mul_eq_num, sum_eq_single (⟨n, by lia⟩ : Fin q.den)]
  · rw [ite_eq_left (by simp [hn])]
  · intro i _ hi
    rw [ite_eq_right fun h ↦ hi (Fin.ext (by simp; lia)), Int.cast_zero]
  · simp

/-- **A monomial basis adapted to the Newton slopes.** Let `σ` fix `π ≠ 0` and preserve a valuation
`v` with `v π ≠ 1`. If `Φ` is a direct sum of coprime blocks, with Newton slopes `t`, then there is
a basis `e` with `Φ (e j) = π ^ c j • e (τ j)` for a permutation `τ` of the indices which preserves
the slopes `t j` and for integers `c j` which are not of the opposite sign to `t j`. For every
rational number `q`, the `c j` and the `t j` have the same sum over the indices `j` with
`t j = q`. -/
theorem HasBlockSlopes.exists_basis_perm_zpow {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation L Γ₀} (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1) (hσπ : σ π = π)
    (h : Φ.HasBlockSlopes π S) {κ : Type*} [Fintype κ] {t : κ → ℚ} (ht : Φ.HasNewtonSlopes π t) :
    ∃ (e : Basis κ L V) (τ : Equiv.Perm κ) (c : κ → ℤ),
      (∀ j, Φ (e j) = π ^ c j • e (τ j)) ∧ (∀ j, t (τ j) = t j) ∧
      (∀ j, 0 ≤ t j → 0 ≤ c j) ∧ (∀ j, t j ≤ 0 → c j ≤ 0) ∧
      ∀ q, ∑ j with t j = q, (c j : ℚ) = ∑ j with t j = q, t j := by
  classical
  obtain ⟨e, he⟩ := hasBlockSlopes_iff.1 h
  obtain ⟨ε, hε'⟩ := exists_equiv_of_occCount_eq (u := t)
    (v := fun x : Σ q : S, Fin (q : ℚ).den ↦ (x.1 : ℚ)) fun q ↦ by
      rw [occCount_eq_card_filter, occCount_eq_card_filter]
      exact ht.card_filter_eq hv hπ hvπ (h.hasNewtonSlopes hσπ) q
  have hε (j : κ) : ((ε j).1 : ℚ) = t j := congrFun hε' j
  refine ⟨e.reindex ε.symm, (ε.trans (Equiv.sigmaCongrRight fun q ↦ finRotate _)).trans ε.symm,
    fun j ↦ if ((ε j).2 : ℕ) + 1 = ((ε j).1 : ℚ).den then ((ε j).1 : ℚ).num else 0,
    fun j ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun q ↦ ?_⟩
  · rw [Basis.reindex_apply, Basis.reindex_apply, Equiv.symm_symm, Equiv.trans_apply,
      Equiv.apply_symm_apply]
    rw [Equiv.trans_apply, Equiv.sigmaCongrRight_apply, he]
    beta_reduce
    rw [apply_ite (π ^ ·), zpow_zero]
  · rw [← hε, ← hε j, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.trans_apply,
      Equiv.sigmaCongrRight_apply]
  · beta_reduce
    split_ifs
    exacts [Rat.num_nonneg.2 (hε j ▸ hj), le_rfl]
  · beta_reduce
    split_ifs
    exacts [Rat.num_nonpos.2 (hε j ▸ hj), le_rfl]
  · rw [sum_filter, sum_filter]
    simp only [← hε]
    refine (ε.sum_comp fun x ↦ if (x.1 : ℚ) = q then ((if (x.2 : ℕ) + 1 = (x.1 : ℚ).den then
      (x.1 : ℚ).num else 0 : ℤ) : ℚ) else 0).trans
        (Eq.trans ?_ (ε.sum_comp fun x ↦ if (x.1 : ℚ) = q then (x.1 : ℚ) else 0).symm)
    rw [Fintype.sum_sigma, Fintype.sum_sigma]
    refine sum_congr rfl fun a _ ↦ ?_
    by_cases ha : (a : ℚ) = q
    · simpa only [ite_eq_left ha] using sum_ite_num_eq a
    · simp only [ite_eq_right ha]

/-- **The number of blocks in terms of Newton slopes.** Let `σ` fix `π ≠ 0` and preserve a valuation
`v` with `v π ≠ 1`. If `Φ` has block slopes `S` and Newton slopes `t`, then the number of blocks is
the sum of the inverses of the denominators of the `t j`. -/
theorem HasBlockSlopes.sum_inv_den_eq_card {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation L Γ₀} (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1) (hσπ : σ π = π)
    (h : Φ.HasBlockSlopes π S) {κ : Type*} [Fintype κ] {t : κ → ℚ} (ht : Φ.HasNewtonSlopes π t) :
    ∑ j, ((t j).den : ℚ)⁻¹ = S.card := by
  have hcard := h.card_filter_eq hv hπ hvπ hσπ ht
  rw [sum_comp (fun q : ℚ ↦ (q.den : ℚ)⁻¹) t, ← Multiset.sum_count_eq_card (s := univ.image t)
    fun q hq ↦ ?_, Nat.cast_sum]
  · refine sum_congr rfl fun q _ ↦ ?_
    rw [hcard, nsmul_eq_mul, Nat.cast_mul, mul_comm (q.den : ℚ),
      mul_inv_cancel_right₀ (Nat.cast_ne_zero.2 q.den_ne_zero)]
  · obtain ⟨j, hj⟩ := card_pos.1 (hcard q ▸ Nat.mul_pos q.den_pos (Multiset.count_pos.2 hq))
    exact mem_image.2 ⟨j, mem_univ j, (mem_filter.1 hj).2⟩

/-- **Uniqueness of the block slopes.** If `σ` fixes `π ≠ 0` and preserves a valuation `v` with
`v π ≠ 1`, the multiset of block slopes is determined by `Φ`. -/
theorem HasBlockSlopes.unique {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation L Γ₀} (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1) (hσπ : σ π = π)
    (hS : Φ.HasBlockSlopes π S) (hT : Φ.HasBlockSlopes π T) : S = T :=
  Multiset.ext.2 fun q => Nat.eq_of_mul_eq_mul_left q.den_pos <|
    (hS.card_filter_eq hv hπ hvπ hσπ (hT.hasNewtonSlopes hσπ) q).symm.trans
      (hT.card_filter_eq hv hπ hvπ hσπ (hT.hasNewtonSlopes hσπ) q)

/-- **Direct sums of blocks are classified by their slopes.** If `σ` fixes `π ≠ 0` and preserves a
valuation `v` with `v π ≠ 1`, two maps with block slopes `S` and `T` are isomorphic exactly when
`S = T`. -/
theorem HasBlockSlopes.exists_linearEquiv_iff {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation L Γ₀} (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1) (hσπ : σ π = π)
    (hΦ : Φ.HasBlockSlopes π S) (hΨ : Ψ.HasBlockSlopes π T) :
    (∃ g : V ≃ₗ[L] W, ∀ x, g (Φ x) = Ψ (g x)) ↔ S = T :=
  ⟨fun ⟨g, hg⟩ => (hΦ.of_linearEquiv g hg).unique hv hπ hvπ hσπ hΨ,
    fun h => hΦ.exists_linearEquiv (h ▸ hΨ)⟩

/-- Every finite multiset of rational numbers is the multiset of block slopes of some
`σ`-semilinear map. -/
theorem _root_.TauCeti.exists_hasBlockSlopes (σ : L →+* L) (π : L) (S : Multiset ℚ) :
    ∃ Φ : ((Σ q : S, Fin (q : ℚ).den) → L) →ₛₗ[σ] ((Σ q : S, Fin (q : ℚ).den) → L),
      Φ.HasBlockSlopes π S := by
  classical
  refine ⟨(Matrix.of fun x y => (if (y.2 : ℕ) + 1 = (y.1 : ℚ).den then π ^ (y.1 : ℚ).num else 1) *
    (Pi.single ⟨y.1, finRotate _ y.2⟩ 1 : _ → L) x).mulVecSemilinear σ, Pi.basisFun L _,
    fun q j => ?_⟩
  ext x
  rw [Pi.basisFun_apply, Matrix.mulVecSemilinear_single_one, Matrix.col_apply, Matrix.of_apply,
    Pi.basisFun_apply, Pi.smul_apply, smul_eq_mul]

/-- Let `σ` fix `π ≠ 0` and have elements of every minimal period `n ≥ 1`. If each rational number
`q` occurs `q.den * S.count q` times in a tuple of Newton slopes of `Φ`, then `Φ` is a direct sum of
blocks with multiset of slopes `S`. -/
theorem HasNewtonSlopes.hasBlockSlopes {ι : Type*} [Fintype ι] (hπ : π ≠ 0) (hσπ : σ π = π)
    (hσ : ∀ n ≠ 0, ∃ c, minimalPeriod σ c = n) {s : ι → ℚ} (h : Φ.HasNewtonSlopes π s)
    (hS : ∀ q, #{i | s i = q} = q.den * S.count q) : Φ.HasBlockSlopes π S := by
  obtain ⟨Ψ, hΨ⟩ := TauCeti.exists_hasBlockSlopes σ π S
  obtain ⟨ε, hε⟩ := exists_equiv_of_occCount_eq (u := s)
    (v := fun x : Σ q : S, Fin (q : ℚ).den => (x.1 : ℚ)) fun q => by
      rw [occCount_eq_card_filter, hS, occCount_sigma_fst (f := fun a : S => (a : ℚ))
        fun a ha => by rw [Nat.card_fin, ha], occCount_multiset_coe]
  exact hΨ.exists_linearEquiv_iff_hasBlockSlopes.1
    (h.exists_linearEquiv hπ hσπ hσ (hε ▸ (hΨ.hasNewtonSlopes hσπ).comp_equiv ε))

/-- **Decomposition into blocks.** Let `σ` fix `π ≠ 0` and have elements of every minimal period
`n ≥ 1`. If `Φ` has a tuple of Newton slopes in which the multiplicity of each `q` is divisible by
its denominator, then `Φ` is a direct sum of coprime blocks. When `σ` preserves a discrete valuation
with uniformizer `π`, the divisibility is automatic
(`LinearMap.HasNewtonSlopes.den_dvd_card_filter`). -/
theorem HasNewtonSlopes.exists_hasBlockSlopes {ι : Type*} [Fintype ι] (hπ : π ≠ 0) (hσπ : σ π = π)
    (hσ : ∀ n ≠ 0, ∃ c, minimalPeriod σ c = n) {s : ι → ℚ} (h : Φ.HasNewtonSlopes π s)
    (hs : ∀ q : ℚ, q.den ∣ #{i | s i = q}) : ∃ S, Φ.HasBlockSlopes π S := by
  choose m hm using hs
  refine ⟨∑ q ∈ univ.image s, Multiset.replicate (m q) q,
    h.hasBlockSlopes hπ hσπ hσ fun q => ?_⟩
  simp only [Multiset.count_sum', Multiset.count_replicate, sum_ite_eq', mem_image, mem_univ,
    true_and]
  split_ifs with hq
  · exact hm q
  · simpa [filter_eq_empty_iff] using hq

section IsDiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p f : ℕ}
  [Fact p.Prime] [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)]
  [IsAdicComplete (maximalIdeal O) O] {φ : O →+* O} {ϖ : O} [Algebra O L] [IsFractionRing O L]

/-- **The Dieudonné–Manin classification.** Let `O` be a complete discrete valuation ring with
algebraically closed residue field of characteristic `p`, let `φ` be an endomorphism of `O` which
fixes the uniformizer `ϖ` and lifts the `p ^ f`-power Frobenius, with `f ≠ 0`, and let `σ` be its
extension to the fraction field `L`. Every injective `σ`-semilinear endomorphism of a
finite-dimensional `L`-vector space is a direct sum of blocks `D(s, r)` with `s` and `r` coprime,
and the multiset of the slopes `s / r` is unique. -/
theorem existsUnique_hasBlockSlopes [FiniteDimensional L V]
    (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hϖ : Irreducible ϖ) (hφϖ : φ ϖ = ϖ)
    (hΦ : Injective Φ) : ∃! S, Φ.HasBlockSlopes (algebraMap O L ϖ) S := by
  have hv := TauCeti.IsDiscreteValuationRing.valuation_map_eq_of_irreducible hσ
    (hφϖ.symm ▸ hϖ : Irreducible (φ ϖ))
  have hϖv := TauCeti.IsDiscreteValuationRing.isUniformizer_algebraMap_of_irreducible L hϖ
  have hσϖ : σ (algebraMap O L ϖ) = algebraMap O L ϖ := by rw [hσ, hφϖ]
  obtain ⟨s, hs⟩ := exists_hasNewtonSlopes hσ hf hφ hϖ hφϖ hΦ rfl
  obtain ⟨S, hS⟩ := hs.exists_hasBlockSlopes hϖv.ne_zero hσϖ
    (fun _ => TauCeti.IsLocalRing.exists_minimalPeriod_eq_of_injective
      (IsFractionRing.injective O L) hσ hf hφ) (hs.den_dvd_card_filter hv hϖv)
  exact ⟨S, hS, fun T hT => hT.unique hv hϖv.ne_zero hϖv.val_lt_one.ne hσϖ hS⟩

/-- **Bound for the number of summands.** In the situation of the Dieudonné–Manin classification
(`LinearMap.existsUnique_hasBlockSlopes`), let `Φ` be a direct sum of blocks. If the space is a
direct sum of `Φ`-stable subspaces, then the number of nonzero summands is at most the number of
blocks. -/
theorem HasBlockSlopes.ncard_ne_bot_le_card
    (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hϖ : Irreducible ϖ) (hφϖ : φ ϖ = ϖ)
    (hS : Φ.HasBlockSlopes (algebraMap O L ϖ) S) {J : Type*} [DecidableEq J]
    {W : J → Submodule L V} (hW : DirectSum.IsInternal W) (hstable : ∀ j, ∀ v ∈ W j, Φ v ∈ W j) :
    {j | W j ≠ ⊥}.ncard ≤ S.card := by
  classical
  have := hS.finiteDimensional
  have hΦ := hS.injective
    (TauCeti.IsDiscreteValuationRing.isUniformizer_algebraMap_of_irreducible L hϖ).ne_zero
  have := hW.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have hinj (j) : Injective (Φ.restrict (hstable j)) := fun x y hxy ↦
    Subtype.ext (hΦ (by simpa only [LinearMap.coe_restrict_apply] using congrArg Subtype.val hxy))
  choose T hT using fun j ↦ (existsUnique_hasBlockSlopes hσ hf hφ hϖ hφϖ (hinj j)).exists
  have hTpos (j : {j | W j ≠ ⊥}) : 1 ≤ (T j).card := Multiset.card_pos.2 fun h ↦
    j.property (Submodule.subsingleton_iff_eq_bot.1 (hasBlockSlopes_zero_iff.1 (h ▸ hT j)))
  have hST : S = ∑ j : {j | W j ≠ ⊥}, T j :=
    (existsUnique_hasBlockSlopes hσ hf hφ hϖ hφϖ hΦ).unique hS (.of_isInternal
      (DirectSum.isInternal_ne_bot_iff.2 hW) (fun j ↦ hstable j) fun j ↦ hT j)
  calc {j | W j ≠ ⊥}.ncard = ∑ _j : {j | W j ≠ ⊥}, 1 := by simp
    _ ≤ ∑ j : {j | W j ≠ ⊥}, (T j).card := Finset.sum_le_sum fun j _ ↦ hTpos j
    _ = S.card := by rw [hST, Multiset.card_sum]

end IsDiscreteValuationRing

end LinearMap
