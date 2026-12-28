/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TwistedConjClasses.Pi
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Diagonal
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
public import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.NewtonSlopes
import TauCeti.Data.Rat.NumDenDvd
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation
import TauCeti.RingTheory.Isocrystal.DecentBasis.BlockDiagonal

/-!
# Fibres of the map from a block Levi to `B(GL_n)`

The block diagonal embedding sends a family of twisted conjugacy classes to a single class.
Its Newton slopes are the concatenation of the slopes of the blocks. Over the completion of
the maximal unramified extension of a local field, the fibre over a basic class of slope `q`
is a singleton if the denominator of `q` divides every block size, and is empty otherwise.

This is the split general linear case of the basic Levi fibre theorem discussed in
X. He, *Cordial elements and dimensions of affine Deligne-Lusztig varieties*, §6.2.
The argument uses the Dieudonné–Manin classification and allows blocks of unequal sizes.
-/

public section

open Function Matrix MonoidHom
open scoped MatrixGroups Finset

namespace MonoidHom.TwistedConjClasses

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
  [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

section Ring

variable {R : Type*} [CommRing R] (σ : R →+* R)

variable (κ) in
/-- The map from the twisted classes of the factors of the block Levi to twisted classes
of the ambient general linear group. -/
noncomputable def blockDiagonal :
    (∀ i, (GeneralLinearGroup.map (n := κ i) σ).TwistedConjClasses) →
      (GeneralLinearGroup.map (n := Σ i, κ i) σ).TwistedConjClasses :=
  map (TauCeti.blockDiagonal'GL R κ) (by
    apply MonoidHom.ext
    intro g
    rw [comp_apply, comp_apply, Units.ext_iff]
    simp only [TauCeti.coe_blockDiagonal'GL, GeneralLinearGroup.val_map_apply, piMap_apply,
      blockDiagonal'_map _ _ (map_zero σ)])
    ∘ (piEquiv fun i ↦ GeneralLinearGroup.map (n := κ i) σ).symm

/-- On representatives the Levi map takes the block diagonal matrix. -/
@[simp]
theorem blockDiagonal_mk (g : ∀ i, GL (κ i) R) :
    blockDiagonal κ σ (fun i ↦ mk (GeneralLinearGroup.map σ) (g i)) =
      mk (GeneralLinearGroup.map σ) (TauCeti.blockDiagonal'GL R κ g) := by
  rw [blockDiagonal, Function.comp_apply, piEquiv_symm_mk, map_mk]

end Ring

variable {L : Type*} [Field L] {σ : L →+* L} {π : L}
  {c : ∀ i, (GeneralLinearGroup.map (n := κ i) σ).TwistedConjClasses}
  {b : (GeneralLinearGroup.map (n := Σ i, κ i) σ).TwistedConjClasses}

/-- The slopes of a block diagonal class are obtained by concatenating the slope tuples of
its blocks, in any order within each block. -/
theorem hasNewtonSlopes_blockDiagonal (hσπ : σ π = π) {η : ι → Type*} {s : ∀ i, η i → ℚ}
    (hs : ∀ i, (c i).HasNewtonSlopes π (s i)) :
    (blockDiagonal κ σ c).HasNewtonSlopes π (Sigma.uncurry s) := by
  choose g hg using fun i ↦ mk_surjective _ (c i)
  rw [← funext hg, blockDiagonal_mk, hasNewtonSlopes_mk, TauCeti.coe_blockDiagonal'GL]
  exact hasNewtonSlopes_mulVecSemilinear_blockDiagonal' hσπ fun i ↦
    hasNewtonSlopes_mk.mp ((hg i).symm ▸ hs i)

/-- Every block inherits a tuple of slopes from the ambient class. Its indices embed into
the indices of the given tuple. -/
theorem exists_embedding_hasNewtonSlopes_of_blockDiagonal {α : Type*} {t : α → ℚ}
    (ht : (blockDiagonal κ σ c).HasNewtonSlopes π t) (i : ι) :
    ∃ e : κ i ↪ α, (c i).HasNewtonSlopes π (t ∘ e) := by
  choose g hg using fun i ↦ mk_surjective _ (c i)
  rw [← funext hg, blockDiagonal_mk, hasNewtonSlopes_mk, TauCeti.coe_blockDiagonal'GL] at ht
  obtain ⟨u, hu⟩ := exists_set_hasNewtonSlopes_of_blockDiagonal' ht i
  have hi := hasNewtonSlopes_mk.mpr hu
  rw [hg] at hi
  obtain ⟨e⟩ := hi.nonempty_equiv
  exact ⟨e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ u)),
    (hasNewtonSlopes_comp_equiv_iff e.symm).mpr hi⟩

/-- A block diagonal class has constant slope `q` exactly when each block has slope `q`.
This holds even without a valuation. -/
theorem hasNewtonSlopes_blockDiagonal_const_iff (hσπ : σ π = π) {q : ℚ} :
    (blockDiagonal κ σ c).HasNewtonSlopes π (fun _ : Sigma κ ↦ q) ↔
      ∀ i, (c i).HasNewtonSlopes π (fun _ : κ i ↦ q) := by
  refine ⟨fun h i ↦ ?_, fun h ↦ hasNewtonSlopes_blockDiagonal hσπ h⟩
  obtain ⟨_, hi⟩ := exists_embedding_hasNewtonSlopes_of_blockDiagonal h i
  exact hi

section Classification

variable (hσπ : σ π = π) (hper : ∀ n ≠ 0, ∃ x, minimalPeriod σ x = n)
include hσπ hper

/-- **Uniqueness in a basic Levi fibre.** For an endomorphism fixing `π` with elements of
every positive minimal period, at most one family of classes maps to a given basic class. -/
theorem IsBasic.subsingleton_fiber_blockDiagonal (hb : b.IsBasic π) :
    {c | blockDiagonal κ σ c = b}.Subsingleton := by
  obtain ⟨q, hq⟩ := isBasic_iff.mp hb
  have key (d) (hd : blockDiagonal κ σ d = b) :=
    (hasNewtonSlopes_blockDiagonal_const_iff hσπ).mp (hd.symm ▸ hq)
  exact fun c hc d hd ↦ funext fun i ↦
    (key c hc i).eq_of_hasNewtonSlopes hσπ hper (key d hd i)

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation L Γ₀} (hv : ∀ x, v (σ x) = v x)
include hv

/-- **Levi fibre criterion.** A family lies over a class with slopes `t` exactly when a
permutation of `t` gives a tuple of slopes of each block upon restriction to that block. -/
theorem blockDiagonal_eq_iff (hvπ : v π ≠ 1) {α : Type*} {t : α → ℚ}
    (ht : b.HasNewtonSlopes π t) :
    blockDiagonal κ σ c = b ↔
      ∃ e : Sigma κ ≃ α, ∀ i, (c i).HasNewtonSlopes π fun j : κ i ↦ t (e ⟨i, j⟩) := by
  constructor
  · rintro rfl
    choose f hf using exists_embedding_hasNewtonSlopes_of_blockDiagonal ht
    obtain ⟨e, he⟩ := (hasNewtonSlopes_blockDiagonal hσπ hf).exists_equiv hv hvπ ht
    refine ⟨e, fun i ↦ ?_⟩
    have hi : (fun j : κ i ↦ t (e ⟨i, j⟩)) = t ∘ f i := funext fun j ↦ congrFun he ⟨i, j⟩
    rw [hi]
    exact hf i
  · rintro ⟨e, he⟩
    exact (hasNewtonSlopes_blockDiagonal hσπ he).eq_of_hasNewtonSlopes hσπ hper
      ((hasNewtonSlopes_comp_equiv_iff e).mpr ht)

/-- Only finitely many Levi classes map to a given class admitting Newton slopes. -/
theorem finite_fiber_blockDiagonal (hvπ : v π ≠ 1) {α : Type*} {t : α → ℚ}
    (ht : b.HasNewtonSlopes π t) : {c | blockDiagonal κ σ c = b}.Finite := by
  have := Finite.of_equiv (Sigma κ) ht.nonempty_equiv.some.symm
  simp_rw [blockDiagonal_eq_iff hσπ hper hv hvπ ht, Set.ofPred_exists]
  refine Set.finite_iUnion fun e ↦ Set.Subsingleton.finite ?_
  exact fun c hc d hd ↦ funext fun i ↦ (hc i).eq_of_hasNewtonSlopes hσπ hper (hd i)

/-- To lift a class to the Levi, one must distribute its slopes among the blocks so that
the denominator of each slope divides its multiplicity in each block separately. -/
theorem mem_range_blockDiagonal_iff [v.IsRankOneDiscrete] (hπ : v.IsUniformizer π)
    {α : Type*} {t : α → ℚ} (ht : b.HasNewtonSlopes π t) :
    b ∈ Set.range (blockDiagonal κ σ) ↔
      ∃ e : Sigma κ ≃ α, ∀ i (q : ℚ), q.den ∣ #{j : κ i | t (e ⟨i, j⟩) = q} := by
  simp_rw [Set.mem_range, blockDiagonal_eq_iff hσπ hper hv hπ.val_lt_one.ne ht]
  constructor
  · rintro ⟨c, e, he⟩
    refine ⟨e, fun i q ↦ ?_⟩
    obtain ⟨g, hg⟩ := mk_surjective _ (c i)
    exact (hasNewtonSlopes_mk.mp (hg.symm ▸ he i)).den_dvd_card_filter hv hπ q
  · rintro ⟨e, he⟩
    choose c hc using fun i ↦ exists_hasNewtonSlopes hπ.ne_zero hσπ
      (s := fun j : κ i ↦ t (e ⟨i, j⟩))
      (TauCeti.forall_exists_int_card_mul_eq_iff_forall_den_dvd.mpr (he i))
    exact ⟨c, e, hc⟩

/-- **Existence in a basic Levi fibre.** A class of constant slope `q` lifts precisely when
the denominator of `q` divides every block size. -/
theorem mem_range_blockDiagonal_iff_of_hasNewtonSlopes_const [v.IsRankOneDiscrete]
    (hπ : v.IsUniformizer π) {q : ℚ} (hq : b.HasNewtonSlopes π fun _ : Sigma κ ↦ q) :
    b ∈ Set.range (blockDiagonal κ σ) ↔ ∀ i, q.den ∣ Fintype.card (κ i) := by
  rw [mem_range_blockDiagonal_iff hσπ hper hv hπ hq]
  refine ⟨fun ⟨_, h⟩ i ↦ by simpa using h i q, fun h ↦ ⟨Equiv.refl _, fun i r ↦ ?_⟩⟩
  by_cases hr : q = r
  · subst r
    simpa using h i
  · simp [hr]

end Classification

open scoped WithZero

/-- **Nonuniqueness outside the basic locus.** If two different blocks have a coordinate,
there are two Levi classes with different Kottwitz invariants in the first of these blocks
and the same nonbasic image. This applies in particular to the blocks of sizes one and two
in `GL₃`. -/
theorem exists_blockDiagonal_eq_and_kottwitzInvariant_ne {v : Valuation L ℤᵐ⁰}
    (hv : ∀ x, v (σ x) = v x) (hvπ : v π = WithZero.exp (-1))
    {x y : Sigma κ} (hxy : x.1 ≠ y.1) :
    ∃ c d : ∀ i, (GeneralLinearGroup.map (n := κ i) σ).TwistedConjClasses,
      blockDiagonal κ σ c = blockDiagonal κ σ d ∧ ¬(blockDiagonal κ σ c).IsBasic π ∧
      kottwitzInvariant hv (c x.1) ≠ kottwitzInvariant hv (d x.1) := by
  -- Place the single slope one first at x, then at y.
  let ϖ : Lˣ := Units.mk0 π (v.ne_zero_iff.mp (hvπ ▸ WithZero.exp_ne_zero))
  let μ (a : Sigma κ) (i : ι) (j : κ i) : ℤ := if (⟨i, j⟩ : Sigma κ) = a then 1 else 0
  let c (a : Sigma κ) (i : ι) := mk (GeneralLinearGroup.map σ)
    (GeneralLinearGroup.diagonal fun j ↦ ϖ ^ μ a i j)
  have h (a : Sigma κ) (i : ι) :
      (c a i).HasNewtonSlopes π (fun j : κ i ↦ (μ a i j : ℚ)) :=
    hasNewtonSlopes_mk_diagonal_zpow σ ϖ (μ a i)
  have hne : kottwitzInvariant hv (c x x.1) ≠ kottwitzInvariant hv (c y x.1) := by
    intro he
    have hs := congrArg (Int.cast (R := ℚ)) he
    rw [← (h x x.1).sum_eq_kottwitzInvariant hv hvπ,
      ← (h y x.1).sum_eq_kottwitzInvariant hv hvπ] at hs
    obtain ⟨i, j⟩ := x
    obtain ⟨k, l⟩ := y
    dsimp only at hxy
    simp [μ, hxy] at hs
  have hc (a : Sigma κ) : blockDiagonal κ σ (c a) = mk (GeneralLinearGroup.map σ)
      (GeneralLinearGroup.diagonal fun z ↦ ϖ ^ (if z = a then (1 : ℤ) else 0)) := by
    rw [blockDiagonal_mk]
    apply congrArg
    apply Units.ext
    simp only [TauCeti.coe_blockDiagonal'GL, GeneralLinearGroup.coe_diagonal_apply,
      blockDiagonal'_diagonal, μ, Sigma.eta]
  refine ⟨c x, c y, ?_, ?_, hne⟩
  · rw [hc, hc, mk_eq_mk_iff]
    refine ⟨TauCeti.permutationGL (Equiv.swap x y), ?_⟩
    rw [TauCeti.map_permutationGL, TauCeti.permutationGL_mul_diagGL, mul_inv_cancel_right]
    simp [Equiv.swap_apply_eq_iff]
  · rw [hc]
    have hπ : v π ≠ 1 := by simp [hvπ, ← WithZero.exp_zero]
    have ht := hasNewtonSlopes_mk_diagonal_zpow σ ϖ
      (fun z : Sigma κ ↦ if z = x then 1 else 0)
    intro hb
    have he := (ht.isBasic_iff hv hπ).mp hb x y
    have hy : y ≠ x := fun h ↦ hxy (congrArg Sigma.fst h.symm)
    simp [hy] at he

end MonoidHom.TwistedConjClasses

open ValuativeRel MonoidHom.TwistedConjClasses

namespace TauCeti.MaxUnramifiedCompletion

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
  [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  {b : (GeneralLinearGroup.map (n := Sigma κ)
    (frobenius E : Breve E →+* Breve E)).TwistedConjClasses}

/-- **Basic Levi fibres for `GL_n` over a local field.** A basic class of slope `q` has
exactly one lift to the block Levi if and only if the denominator of `q` divides each
block size. -/
theorem existsUnique_blockDiagonal_iff {π : 𝒪[E]} (hπ : Irreducible π) {q : ℚ}
    (hq : b.HasNewtonSlopes (algebraMap E (Breve E) π) fun _ : Sigma κ ↦ q) :
    (∃! c, TwistedConjClasses.blockDiagonal κ (frobenius E : Breve E →+* Breve E) c = b) ↔
      ∀ i, q.den ∣ Fintype.card (κ i) := by
  have hu := hπ.algebraMap_integer_breve.isUniformizer_valuation (K := Breve E)
  rw [Valuation.HasExtension.val_algebraMap] at hu
  have hper := fun n ↦ exists_minimalPeriod_frobenius_eq E (n := n)
  have hσπ : (frobenius E : Breve E →+* Breve E) (algebraMap E (Breve E) π) =
      algebraMap E (Breve E) π := by simp
  rw [← mem_range_blockDiagonal_iff_of_hasNewtonSlopes_const hσπ hper
    (frobenius_valuation_eq (E := E)) hu hq]
  have hb := (isBasic_iff.mpr ⟨q, hq⟩).subsingleton_fiber_blockDiagonal hσπ hper
  exact ⟨fun h ↦ h.exists, fun ⟨c, hc⟩ ↦ ⟨c, hc, fun _ hd ↦ hb hd hc⟩⟩

end TauCeti.MaxUnramifiedCompletion
