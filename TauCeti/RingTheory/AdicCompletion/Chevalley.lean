/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.FiniteLength
import TauCeti.RingTheory.Ideal.KrullIntersection
import TauCeti.RingTheory.Length

/-!
# Chevalley's lemma

Let `R` be a Noetherian local ring with maximal ideal `𝔪` and let `M` be a finite `R`-module that
is precomplete for the `𝔪`-adic topology, for instance a finite module over a complete Noetherian
local ring. *Chevalley's lemma* says that a decreasing sequence of submodules `N₀ ⊇ N₁ ⊇ ⋯` of `M`
with zero intersection is eventually contained in every `𝔪 ^ q M`. Equivalently, on `M` every
decreasing sequence of submodules with zero intersection defines a topology at least as fine as the
`𝔪`-adic one. This is what makes complete Noetherian local rings behave like compact spaces: a
condition detected on the quotients by such a sequence is detected on each truncation
`M ⧸ 𝔪 ^ q M`, and conversely.

The lemma is proved here in its general form, for an arbitrary family `(N i)` of submodules: for
every `q`, a finite intersection of the `N i` lies in `(⨅ i, N i) ⊔ 𝔪 ^ q M`. When the family is
directed downwards, as a decreasing sequence is, a single member of it does. Applied to the
pullbacks of the powers of the maximal ideals along a family of maps `fᵢ : R → Sᵢ` of local rings
whose kernels have zero intersection, with `R` complete Noetherian and each `Sᵢ` separated, it says
that every power of `𝔪_R` contains finitely many such pullbacks; for a single injective map `f`,
it contains the pullback of some power of `𝔪_S`.

The proof works one truncation at a time. Modulo `𝔪 ^ (r + 1) M`, which has finite length, the
images of the finite intersections have a smallest member. These smallest members are compatible
as `r` grows, so an element of the one at level `q` lifts to a compatible sequence of elements of
the smallest members at all higher levels. By precompleteness the sequence has a limit, which lies
in every `N i`, since submodules of a finite module over a Noetherian local ring are closed by
Krull's intersection theorem.

## Main results

* `TauCeti.exists_finset_biInf_le_iInf_sup_pow_smul_top`: **Chevalley's lemma** for an arbitrary
  family of submodules.
* `Directed.exists_le_iInf_sup_pow_smul_top`: the same for a family directed downwards, such as a
  decreasing sequence, where a single member of the family suffices.
* `TauCeti.exists_finset_biInf_comap_pow_le_pow`: for a family of ring homomorphisms
  `fᵢ : R →+* Sᵢ` to separated local rings whose kernels have zero intersection, with `R`
  complete, every power of `𝔪_R` contains finitely many pullbacks of powers of the `𝔪_{Sᵢ}`.
* `TauCeti.exists_comap_pow_le_pow_of_injective`: for an injective ring homomorphism `f : R →+* S`
  to a separated local ring, with `R` complete, every power of `𝔪_R` contains the pullback of a
  power of `𝔪_S`.

## References

* C. Chevalley, *On the theory of local rings*, Ann. of Math. 44 (1943), Lemma 7.
* H. Matsumura, *Commutative ring theory*, Exercise 8.7.
* [Stacks Project, Lemma 90.4.7 (06GZ)](https://stacks.math.columbia.edu/tag/06GZ)
-/

public section

open IsLocalRing

namespace TauCeti

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- Modulo `𝔪 ^ (r + 1) M` the images of the finite intersections of a family of submodules have
a smallest member, since `M ⧸ 𝔪 ^ (r + 1) M` has finite length. -/
private theorem exists_finset_biInf_sup_le {ι : Type*} (F : ι → Submodule R M) (r : ℕ) :
    ∃ s₀ : Finset ι, ∀ s : Finset ι,
      (⨅ i ∈ s₀, F i) ⊔ maximalIdeal R ^ (r + 1) • (⊤ : Submodule R M) ≤
        (⨅ i ∈ s, F i) ⊔ maximalIdeal R ^ (r + 1) • (⊤ : Submodule R M) := by
  classical
  set N := maximalIdeal R ^ (r + 1) • (⊤ : Submodule R M)
  have hrad : (maximalIdeal R ^ (r + 1)).radical.IsMaximal := by
    rw [Ideal.radical_pow (maximalIdeal R) r.succ_ne_zero,
      (maximalIdeal.isMaximal R).isPrime.radical]
    exact maximalIdeal.isMaximal R
  have : IsArtinian R (M ⧸ N) := (isFiniteLength_iff_isNoetherian_isArtinian.mp
    (Ideal.isFiniteLength_quotient_smul_top_of_isMaximal_radical _ hrad M)).2
  let φ : Finset ι → Submodule R (M ⧸ N) := fun s ↦ (⨅ i ∈ s, F i).map N.mkQ
  obtain ⟨_, ⟨s₀, rfl⟩, hmin⟩ := wellFounded_lt.has_min (Set.range φ) ⟨φ ∅, ∅, rfl⟩
  refine ⟨s₀, fun s ↦ ?_⟩
  -- `φ` is antitone, so `φ (s₀ ∪ s) ≤ φ s₀`, and minimality makes this an equality.
  have hanti : ∀ {t t' : Finset ι}, t ⊆ t' → φ t' ≤ φ t := fun h ↦
    Submodule.map_mono (biInf_mono fun _ hi ↦ h hi)
  have heq : φ (s₀ ∪ s) = φ s₀ :=
    (hanti Finset.subset_union_left).eq_of_not_lt (hmin _ ⟨_, rfl⟩)
  have hle : φ s₀ ≤ φ s := heq ▸ hanti Finset.subset_union_right
  have := Submodule.comap_mono (f := N.mkQ) hle
  simpa only [φ, Submodule.comap_map_mkQ, sup_comm] using this

/-- **Chevalley's lemma.** Let `M` be a finite module over a Noetherian local ring `R`, precomplete
for the `𝔪`-adic topology. For every family of submodules `F i` of `M` and every `q`, some finite
intersection of the `F i` lies in `(⨅ i, F i) ⊔ 𝔪 ^ q M`. In particular, if the `F i` have zero
intersection, then some finite intersection of them lies in `𝔪 ^ q M`. -/
theorem exists_finset_biInf_le_iInf_sup_pow_smul_top [IsPrecomplete (maximalIdeal R) M]
    {ι : Type*} (F : ι → Submodule R M) (q : ℕ) :
    ∃ s : Finset ι, ⨅ i ∈ s, F i ≤ (⨅ i, F i) ⊔ maximalIdeal R ^ q • (⊤ : Submodule R M) := by
  classical
  set P : ℕ → Submodule R M := fun r ↦ (maximalIdeal R ^ (r + 1) • ⊤ : Submodule R M)
  have hP_le : ∀ r n, n ≤ r + 1 → P r ≤ maximalIdeal R ^ n • ⊤ := fun _ _ h ↦
    Submodule.smul_mono_left (Ideal.pow_le_pow_right h)
  -- `K r`, the smallest image modulo `P r` of a finite intersection, and its properties.
  choose S hS using exists_finset_biInf_sup_le F
  set K : ℕ → Submodule R M := fun r ↦ (⨅ i ∈ S r, F i) ⊔ P r
  have hKP : ∀ r, P r ≤ K r := fun r ↦ le_sup_right
  have hK_step : ∀ r, K r ≤ K (r + 1) ⊔ P r := fun r ↦
    (hS r (S (r + 1))).trans (sup_le_sup_right le_sup_left _)
  refine ⟨S q, fun x hx ↦ ?_⟩
  -- Lift `x` to a sequence `a t ∈ K (q + t)` with `a t - a (t + 1) ∈ P (q + t)`.
  have step : ∀ t, ∀ y ∈ K (q + t), ∃ z ∈ K (q + t + 1), y - z ∈ P (q + t) := fun t y hy ↦ by
    obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp (hK_step _ hy)
    exact ⟨z, hz, by simpa using hw⟩
  choose! g hg₁ hg₂ using step
  let a : ℕ → M := fun t ↦ Nat.rec x (fun t y ↦ g t y) t
  have ha : ∀ t, a t ∈ K (q + t) := fun t ↦ by
    induction t with
    | zero => exact (le_sup_left : _ ≤ K q) hx
    | succ t ih => exact hg₁ t _ ih
  have ha_succ : ∀ t, a t - a (t + 1) ∈ P (q + t) := fun t ↦ hg₂ t _ (ha t)
  have ha_cauchy : ∀ {m n}, m ≤ n → a m - a n ∈ P (q + m) := fun {m n} hmn ↦ by
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      rw [← sub_add_sub_cancel _ (a n)]
      exact add_mem ih (hP_le _ _ (by omega) (ha_succ n))
  -- The limit `L` of the sequence lies in every `K (q + t)`, hence in every `F i`.
  obtain ⟨L, hL⟩ := ‹IsPrecomplete (maximalIdeal R) M›.prec (f := a) fun {m n} hmn ↦ by
    rw [SModEq.sub_mem]
    exact hP_le _ _ (by omega) (ha_cauchy hmn)
  have hL_sub : ∀ t, a t - L ∈ P (q + t) := fun t ↦ by
    rw [← sub_add_sub_cancel _ (a (q + t + 1))]
    exact add_mem (ha_cauchy (m := t) (n := q + t + 1) (by omega)) (SModEq.sub_mem.mp (hL _))
  have hLK : ∀ t, L ∈ K (q + t) := fun t ↦ by
    simpa using sub_mem (ha t) (hKP _ (hL_sub t))
  have hLF : L ∈ ⨅ i, F i := (Submodule.mem_iInf _).mpr fun i ↦ by
    -- Submodules are closed by Krull's intersection theorem.
    rw [← Ideal.iInf_sup_pow_smul_eq_of_le_jacobson _ (ringJacobson_eq_maximalIdeal R).ge (F i),
      Submodule.mem_iInf]
    intro n
    have h := hS (q + n) {i} (hLK n)
    rw [Finset.iInf_singleton] at h
    exact sup_le_sup_left (hP_le (q + n) n (by omega)) (F i) h
  -- Finally `x = L + (x - L)` with `x - L ∈ P q ≤ 𝔪 ^ q M`.
  rw [show x = L + (x - L) by abel]
  exact Submodule.add_mem_sup hLF (hP_le q q (by omega) (hL_sub 0 : x - L ∈ P q))

end TauCeti

open TauCeti in
/-- **Chevalley's lemma** for a family directed downwards, such as a decreasing sequence. Let `M` be
a finite module over a Noetherian local ring `R`, precomplete for the `𝔪`-adic topology, and let
`F` be a nonempty family of submodules of `M` directed downwards. For every `q`, some `F i` lies
in `(⨅ i, F i) ⊔ 𝔪 ^ q M`; if the `F i` have zero intersection, some `F i` lies in `𝔪 ^ q M`. -/
theorem Directed.exists_le_iInf_sup_pow_smul_top {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [IsPrecomplete (maximalIdeal R) M] {ι : Type*} [Nonempty ι] {F : ι → Submodule R M}
    (hF : Directed (· ≥ ·) F) (q : ℕ) :
    ∃ i, F i ≤ (⨅ i, F i) ⊔ maximalIdeal R ^ q • (⊤ : Submodule R M) := by
  obtain ⟨s, hs⟩ := exists_finset_biInf_le_iInf_sup_pow_smul_top F q
  obtain ⟨i, hi⟩ := hF.finset_le s
  exact ⟨i, (le_iInf₂ hi).trans hs⟩

namespace TauCeti

/-- Let `fᵢ : R →+* Sᵢ` be ring homomorphisms from a complete Noetherian local ring to local rings
that are separated for their maximal-ideal-adic topologies, such as Noetherian local rings, and
suppose that the kernels of the `fᵢ` have zero intersection. Then every power of the maximal ideal
of `R` contains the intersection of finitely many pullbacks of powers of the maximal ideals of the
`Sᵢ`. This is Chevalley's lemma applied to all these pullbacks. -/
theorem exists_finset_biInf_comap_pow_le_pow {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [IsPrecomplete (maximalIdeal R) R] {ι : Type*} {S : ι → Type*}
    [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)] [∀ i, IsHausdorff (maximalIdeal (S i)) (S i)]
    (f : ∀ i, R →+* S i) (hf : ⨅ i, RingHom.ker (f i) = ⊥) (q : ℕ) :
    ∃ s : Finset (ι × ℕ),
      ⨅ p ∈ s, (maximalIdeal (S p.1) ^ p.2).comap (f p.1) ≤ maximalIdeal R ^ q := by
  have hbot : ⨅ p : ι × ℕ, (maximalIdeal (S p.1) ^ p.2).comap (f p.1) = ⊥ := by
    rw [iInf_prod, ← hf]
    refine iInf_congr fun i ↦ ?_
    have hS := IsHausdorff.iInf_pow_smul (I := maximalIdeal (S i)) (M := S i) inferInstance
    simp only [smul_eq_mul, Ideal.mul_top] at hS
    rw [RingHom.ker_eq_comap_bot, ← hS, Ideal.comap_iInf]
  obtain ⟨s, hs⟩ := exists_finset_biInf_le_iInf_sup_pow_smul_top (M := R)
    (fun p : ι × ℕ ↦ (maximalIdeal (S p.1) ^ p.2).comap (f p.1)) q
  refine ⟨s, hs.trans ?_⟩
  rw [hbot, bot_sup_eq, smul_eq_mul, Ideal.mul_top]

/-- Let `f : R →+* S` be an injective ring homomorphism from a complete Noetherian local ring to a
local ring `S` that is separated for its maximal-ideal-adic topology, such as a Noetherian local
ring. Then every power of the maximal ideal of `R` contains the pullback of some
power of the maximal ideal of `S`. -/
theorem exists_comap_pow_le_pow_of_injective {R S : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [IsPrecomplete (maximalIdeal R) R] [CommRing S] [IsLocalRing S]
    [IsHausdorff (maximalIdeal S) S] {f : R →+* S} (hf : Function.Injective f) (q : ℕ) :
    ∃ n, (maximalIdeal S ^ n).comap f ≤ maximalIdeal R ^ q := by
  obtain ⟨s, hs⟩ := exists_finset_biInf_comap_pow_le_pow (fun _ : Unit ↦ f)
    (by simpa using (RingHom.injective_iff_ker_eq_bot f).mp hf) q
  exact ⟨s.sup Prod.snd, (le_iInf₂ fun p hp ↦
    Ideal.comap_mono (Ideal.pow_le_pow_right (Finset.le_sup (f := Prod.snd) hp))).trans hs⟩

end TauCeti
