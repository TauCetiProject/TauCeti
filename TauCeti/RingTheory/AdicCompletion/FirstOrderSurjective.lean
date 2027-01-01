/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Unramified.Basic
public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.Ideal.Cotangent.LocalRing
import TauCeti.LinearAlgebra.Submodule.Filtration
import TauCeti.RingTheory.Unramified.AdicCompletion

/-!
# Surjectivity on adic completions is a first-order condition

Let `f : A →+* B` be a homomorphism of commutative rings, `J` an ideal of `B` and `J.comap f` its
preimage in `A`. The induced map from the `J.comap f`-adic completion of `A` to the `J`-adic
completion of `B` is surjective if and only if `f` is surjective modulo `J ^ 2`, that is, every
`b : B` is congruent to some `f a` modulo `J ^ 2`
(`AdicCompletion.mapₐ_surjective_iff_forall_exists_sub_mem_sq`). Surjectivity modulo `J` alone is
not enough. The proof is by successive approximation: if `f` is surjective modulo `J ^ 2`, every
element of `J ^ n` is congruent modulo `J ^ (n + 1)` to the image of an element of
`(J.comap f) ^ n`.

Let now `f` be a local homomorphism of local rings with maximal ideals `𝔪_A` and `𝔪_B`, and take
`J = 𝔪_B`, so that `J.comap f = 𝔪_A`. Then `f` is surjective modulo `𝔪_B ^ 2` if and only if it is
surjective on residue fields and on cotangent spaces. If `𝔪_B` is finitely generated, Nakayama's
lemma gives another form of the condition: `f` is surjective on residue fields and `𝔪_A B = 𝔪_B`.
In that case the surjectivity on completions is an instance of `AdicCompletion.mapₐ_surjective`. In
general `𝔪_A B` can be smaller than `𝔪_B`, for instance if `A` is the residue field of `B` and
`𝔪_B ^ 2 = 𝔪_B ≠ 0`.

Surjectivity modulo `J ^ 2` can be tested after dividing `B` by an ideal contained in the extension
of `J.comap f` to `B` (`Ideal.forall_exists_sub_mem_sq_iff_of_ker_le`), and for formally unramified
local homomorphisms it only depends on the residue fields
(`IsLocalRing.exists_sub_mem_sq_of_formallyUnramified`).

The stalk maps of formal immersions of schemes are the local homomorphisms of this kind.

## Main results

* `Ideal.exists_mem_comap_pow_sub_mem_of_sq` and `Ideal.exists_sub_mem_pow_of_sq`: surjectivity
  modulo `J ^ 2` implies surjectivity on the graded pieces `J ^ n ⧸ J ^ (n + 1)` and modulo every
  power of `J`.
* `AdicCompletion.mapₐ_surjective_of_forall_exists_sub_mem`: a map of completions is surjective if
  the map is surjective on graded pieces.
* `AdicCompletion.mapₐ_surjective_iff_forall_exists_sub_mem_sq`: surjectivity on completions is
  surjectivity modulo `J ^ 2`.
* `IsLocalRing.forall_exists_sub_mem_sq_iff`: surjectivity modulo `𝔪_B ^ 2` is surjectivity on
  residue fields and on cotangent spaces.
* `IsLocalRing.forall_exists_sub_mem_sq_iff_map_maximalIdeal_eq`: if `𝔪_B` is finitely generated,
  surjectivity modulo `𝔪_B ^ 2` is surjectivity on residue fields together with `𝔪_A B = 𝔪_B`.

## References

* [Stacks Project, Lemma 90.4.2 (06GZ)](https://stacks.math.columbia.edu/tag/06GZ):
  surjectivity of a map of complete Noetherian local rings is detected on relative cotangent
  spaces.
-/

public section

namespace Ideal

variable {A B : Type*} [CommRing A] [CommRing B] {f : A →+* B} {J : Ideal B}

/-- Let `f : A →+* B` be surjective modulo `J` and let `I` be an ideal of `A` with `f (I) ⊆ J`. Then
every element of the extension of `I` to `B` is congruent modulo `J ^ 2` to the image of an element
of `I`. -/
theorem exists_mem_sub_mem_sq_of_mem_map {I : Ideal A} (hI : I ≤ J.comap f)
    (h : ∀ b, ∃ a, b - f a ∈ J) {y : B} (hy : y ∈ I.map f) : ∃ x ∈ I, y - f x ∈ J ^ 2 := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, by simp⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨x, hx, hxy⟩ := hy
    obtain ⟨w, hw, hwz⟩ := hz
    exact ⟨x + w, add_mem hx hw, by simpa [add_sub_add_comm] using add_mem hxy hwz⟩
  | smul b y _ hy =>
    obtain ⟨x, hx, hxy⟩ := hy
    obtain ⟨a, ha⟩ := h b
    refine ⟨a * x, mul_mem_left _ _ hx, ?_⟩
    have hsplit : b • y - f (a * x) = b * (y - f x) + (b - f a) * f x := by
      simp only [smul_eq_mul, map_mul]
      ring
    rw [hsplit]
    refine add_mem (mul_mem_left _ _ hxy) ?_
    rw [pow_two]
    exact mul_mem_mul ha (hI hx)

/-- **Surjectivity on graded pieces.** If `f : A →+* B` is surjective modulo `J ^ 2`, then every
element of `J ^ n` is congruent modulo `J ^ (n + 1)` to the image of an element of
`(J.comap f) ^ n`. -/
theorem exists_mem_comap_pow_sub_mem_of_sq (h : ∀ b, ∃ a, b - f a ∈ J ^ 2) (n : ℕ) {y : B}
    (hy : y ∈ J ^ n) : ∃ x ∈ J.comap f ^ n, y - f x ∈ J ^ (n + 1) := by
  induction n generalizing y with
  | zero =>
    obtain ⟨a, ha⟩ := h y
    exact ⟨a, by simp, by simpa using pow_le_self two_ne_zero ha⟩
  | succ n ih =>
    rw [pow_succ] at hy
    induction hy using Submodule.mul_induction_on' with
    | mem_mul_mem u hu v hv =>
      obtain ⟨a, ha, hua⟩ := ih hu
      obtain ⟨c, hvc⟩ := h v
      have hfc : f c ∈ J := by simpa using sub_mem hv (pow_le_self two_ne_zero hvc)
      refine ⟨a * c, pow_succ (J.comap f) n ▸ mul_mem_mul ha (mem_comap.mpr hfc), ?_⟩
      have hsplit : u * v - f (a * c) = u * (v - f c) + (u - f a) * f c := by
        rw [map_mul]
        ring
      rw [hsplit]
      refine add_mem ?_ ?_
      · rw [add_assoc, one_add_one_eq_two, pow_add]
        exact mul_mem_mul hu hvc
      · rw [pow_succ _ (n + 1)]
        exact mul_mem_mul hua hfc
    | add y _ z _ hy hz =>
      obtain ⟨x, hx, hxy⟩ := hy
      obtain ⟨w, hw, hwz⟩ := hz
      exact ⟨x + w, add_mem hx hw, by simpa [add_sub_add_comm] using add_mem hxy hwz⟩

/-- If `f : A →+* B` is surjective modulo `J ^ 2`, then it is surjective modulo every power of
`J`. -/
theorem exists_sub_mem_pow_of_sq (h : ∀ b, ∃ a, b - f a ∈ J ^ 2) (n : ℕ) (b : B) :
    ∃ a, b - f a ∈ J ^ n := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨x, -, hx⟩ := exists_mem_comap_pow_sub_mem_of_sq h n ha
    exact ⟨a + x, by simpa [sub_sub] using hx⟩

/-- **Testing surjectivity on a quotient.** In a commutative square `q ∘ f = g ∘ p` of ring
homomorphisms with `p : A → A'` and `q : B → B'` surjective, let `J` be an ideal of `B` such that
`ker q` is contained in the extension of `J.comap f` to `B`. Then `f` is surjective modulo `J ^ 2`
if and only if `g` is surjective modulo `(J B') ^ 2`. -/
theorem forall_exists_sub_mem_sq_iff_of_ker_le {A' B' : Type*} [CommRing A'] [CommRing B']
    {g : A' →+* B'} {p : A →+* A'} {q : B →+* B'} (hp : Function.Surjective p)
    (hq : Function.Surjective q) (hcomm : q.comp f = g.comp p)
    (hker : RingHom.ker q ≤ (J.comap f).map f) :
    (∀ b, ∃ a, b - f a ∈ J ^ 2) ↔ ∀ b, ∃ a, b - g a ∈ J.map q ^ 2 := by
  have hcomm (a : A) : q (f a) = g (p a) := RingHom.congr_fun hcomm a
  rw [← Ideal.map_pow]
  refine ⟨fun h b ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨b, rfl⟩ := hq b
    obtain ⟨a, ha⟩ := h b
    exact ⟨p a, by simpa [hcomm] using mem_map_of_mem q ha⟩
  -- Lifting from `B'` to `B` gives approximations modulo `J ^ 2 + (J.comap f) B`.
  have key (b : B) : ∃ a, ∃ z ∈ (J.comap f).map f, b - f a - z ∈ J ^ 2 := by
    obtain ⟨a', ha'⟩ := h (q b)
    obtain ⟨a, rfl⟩ := hp a'
    rw [← hcomm, ← map_sub, ← mem_comap, comap_map_of_surjective' q hq] at ha'
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp ha'
    exact ⟨a, z, hker hz, by rwa [← hyz, add_sub_cancel_right]⟩
  have hJ (b : B) : ∃ a, b - f a ∈ J := by
    obtain ⟨a, z, hz, haz⟩ := key b
    exact ⟨a, by simpa using add_mem (pow_le_self two_ne_zero haz) (map_comap_le hz)⟩
  intro b
  obtain ⟨a, z, hz, haz⟩ := key b
  obtain ⟨x, -, hx⟩ := exists_mem_sub_mem_sq_of_mem_map le_rfl hJ hz
  refine ⟨a + x, ?_⟩
  have hsplit : b - f (a + x) = b - f a - z + (z - f x) := by
    rw [map_add]
    ring
  exact hsplit ▸ add_mem haz hx

end Ideal

namespace AdicCompletion

/-- **Surjectivity on completions from the graded pieces.** Let `f` carry `I` into `I'`. If every
element of `I' ^ n` is congruent modulo `I' ^ (n + 1)` to the image of an element of `I ^ n`, for
every `n`, then `f` is surjective on adic completions. Unlike in `AdicCompletion.mapₐ_surjective`,
the ideal `I'` need not be generated by the image of `I`. -/
theorem mapₐ_surjective_of_forall_exists_sub_mem {R S S' : Type*} [CommRing R] [CommRing S]
    [CommRing S'] [Algebra R S] [Algebra R S'] {I : Ideal S} {I' : Ideal S'} (f : S →ₐ[R] S')
    (hf : I ≤ I'.comap f) (h : ∀ n, ∀ y ∈ I' ^ n, ∃ x ∈ I ^ n, y - f x ∈ I' ^ (n + 1)) :
    Function.Surjective (mapₐ f hf) := by
  -- Filter both completions by the kernels of the projections modulo the `n`-th powers.
  have hsurj : Set.SurjOn (mapₐ f hf).toLinearMap
      (LinearMap.ker ((evalₐ I 0).restrictScalars R).toLinearMap)
      (LinearMap.ker ((evalₐ I' 0).restrictScalars R).toLinearMap) := by
    refine LinearMap.surjOn_of_graded_of_exists_limit
      (F := fun n ↦ LinearMap.ker ((evalₐ I n).restrictScalars R).toLinearMap)
      (G := fun n ↦ LinearMap.ker ((evalₐ I' n).restrictScalars R).toLinearMap) _
      (fun x hx ↦ ?_) (fun y hy ↦ ext_evalₐ fun n ↦ by simpa using hy n) (fun n x hx ↦ ?_)
      fun n z hz ↦ ?_
    · -- Representatives of `x n` modulo `I ^ n` form a Cauchy sequence, whose class is the limit.
      choose a ha using fun n ↦ Ideal.Quotient.mk_surjective (evalₐ I n (x n))
      refine ⟨mk I S (.mk I S a fun n ↦ ?_), fun n ↦ ?_⟩
      · have hn : evalₐ I n (x (n + 1)) = evalₐ I n (x n) := by simpa [sub_eq_zero] using hx n
        rw [smul_eq_mul, Ideal.mul_top, SModEq.idealQuotientMk, ha,
          ← evalₐ_eq_mk_of_le n.le_succ (ha (n + 1)).symm, hn]
      · simp [ha]
    · have hx : evalₐ I n x = 0 := by simpa using hx
      simp [hx]
    · obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (evalₐ I' (n + 1) z)
      have hyn : y ∈ I' ^ n := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, ← evalₐ_eq_mk_of_le n.le_succ hy.symm]
        simpa using hz
      obtain ⟨x, hx, hxy⟩ := h n y hyn
      refine ⟨of I S x, by simpa [Ideal.Quotient.eq_zero_iff_mem] using hx, ?_⟩
      have hz : evalₐ I' (n + 1) (z - mapₐ f hf (of I S x)) = 0 := by
        rwa [mapₐ_of, map_sub, ← hy, evalₐ_of, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      simpa using hz
  intro y
  have hy : y ∈ LinearMap.ker ((evalₐ I' 0).restrictScalars R).toLinearMap := by
    have : Subsingleton (S' ⧸ I' ^ 0) := Ideal.Quotient.subsingleton_iff.mpr (by simp)
    exact Subsingleton.elim _ _
  exact hsurj.subset_range hy

/-- **Surjectivity on completions is a first-order condition.** Let `f : S → S'` be a homomorphism
of algebras, `I'` an ideal of `S'` and `I` its preimage in `S`. The induced map from the `I`-adic
completion of `S` to the `I'`-adic completion of `S'` is surjective if and only if `f` is surjective
modulo `I' ^ 2`. -/
theorem mapₐ_surjective_iff_forall_exists_sub_mem_sq {R S S' : Type*} [CommRing R] [CommRing S]
    [CommRing S'] [Algebra R S] [Algebra R S'] {I : Ideal S} {I' : Ideal S'} (f : S →ₐ[R] S')
    (hf : I ≤ I'.comap f) (hI : I'.comap f ≤ I) :
    Function.Surjective (mapₐ f hf) ↔ ∀ b, ∃ a, b - f a ∈ I' ^ 2 := by
  refine ⟨fun h b ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h (of I' S' b)
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evalₐ I 2 x)
    refine ⟨a, Ideal.Quotient.eq.mp ?_⟩
    simpa [← ha] using congr(evalₐ I' 2 $hx).symm
  · refine mapₐ_surjective_of_forall_exists_sub_mem f hf fun n y hy ↦ ?_
    obtain ⟨x, hx, hxy⟩ := Ideal.exists_mem_comap_pow_sub_mem_of_sq (f := (f : S →+* S')) h n hy
    exact ⟨x, Ideal.pow_right_mono hI n hx, hxy⟩

end AdicCompletion

namespace IsLocalRing

variable {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]

/-- **Surjectivity to first order.** A local homomorphism `f : A →+* B` is surjective modulo
`𝔪_B ^ 2` if and only if it is surjective on residue fields and on cotangent spaces. -/
theorem forall_exists_sub_mem_sq_iff (f : A →+* B) [IsLocalHom f] :
    (∀ b, ∃ a, b - f a ∈ maximalIdeal B ^ 2) ↔
      Function.Surjective (ResidueField.map f) ∧ Function.Surjective (cotangentSpaceMap f) := by
  refine ⟨fun h ↦ ⟨fun y ↦ ?_, fun v ↦ ?_⟩, fun ⟨hres, hcot⟩ b ↦ ?_⟩
  · obtain ⟨b, rfl⟩ := residue_surjective y
    obtain ⟨a, ha⟩ := h b
    refine ⟨residue A a, ?_⟩
    rw [ResidueField.map_residue, eq_comm, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact Ideal.pow_le_self two_ne_zero ha
  · obtain ⟨⟨b, hb⟩, rfl⟩ := Ideal.toCotangent_surjective _ v
    obtain ⟨a, ha⟩ := h b
    have hfa : f a ∈ maximalIdeal B := by
      simpa using sub_mem hb (Ideal.pow_le_self two_ne_zero ha)
    have hma : a ∈ maximalIdeal A := by rwa [← maximalIdeal_comap f]
    refine ⟨Ideal.toCotangent _ ⟨a, hma⟩, ?_⟩
    rw [cotangentSpaceMap_toCotangent, eq_comm, Ideal.toCotangent_eq]
    exact ha
  · obtain ⟨y, hy⟩ := hres (residue B b)
    obtain ⟨a, rfl⟩ := residue_surjective y
    have hba : b - f a ∈ maximalIdeal B := by
      rw [← residue_eq_zero_iff, map_sub, ← hy, ResidueField.map_residue, sub_self]
    obtain ⟨v, hv⟩ := hcot (Ideal.toCotangent _ ⟨b - f a, hba⟩)
    obtain ⟨c, rfl⟩ := Ideal.toCotangent_surjective _ v
    rw [cotangentSpaceMap_toCotangent, eq_comm, Ideal.toCotangent_eq] at hv
    exact ⟨a + c, by simpa [sub_sub] using hv⟩

/-- If `𝔪_B` is finitely generated, for instance if `B` is Noetherian, a local homomorphism
`f : A →+* B` is surjective modulo `𝔪_B ^ 2` if and only if it is surjective on residue fields and
`𝔪_A` generates `𝔪_B`. -/
theorem forall_exists_sub_mem_sq_iff_map_maximalIdeal_eq (hB : (maximalIdeal B).FG) (f : A →+* B)
    [IsLocalHom f] :
    (∀ b, ∃ a, b - f a ∈ maximalIdeal B ^ 2) ↔
      Function.Surjective (ResidueField.map f) ∧ (maximalIdeal A).map f = maximalIdeal B := by
  refine ⟨fun h ↦ ⟨((forall_exists_sub_mem_sq_iff f).mp h).1,
    (map_maximalIdeal_le f).antisymm ?_⟩, fun ⟨hres, hmap⟩ b ↦ ?_⟩
  · refine Submodule.le_of_le_smul_of_le_jacobson hB (ringJacobson_eq_maximalIdeal B).ge
      fun y hy ↦ ?_
    obtain ⟨x, hx, hxy⟩ := Ideal.exists_mem_comap_pow_sub_mem_of_sq h 1 (by rwa [pow_one])
    rw [pow_one, maximalIdeal_comap] at hx
    rw [smul_eq_mul, ← pow_two]
    exact Submodule.mem_sup.mpr ⟨f x, Ideal.mem_map_of_mem f hx, y - f x, hxy, by simp⟩
  · have hres' (b : B) : ∃ a, b - f a ∈ maximalIdeal B := by
      obtain ⟨y, hy⟩ := hres (residue B b)
      obtain ⟨a, rfl⟩ := residue_surjective y
      exact ⟨a, by rw [← residue_eq_zero_iff, map_sub, ← hy, ResidueField.map_residue, sub_self]⟩
    obtain ⟨a, ha⟩ := hres' b
    obtain ⟨x, -, hx⟩ := Ideal.exists_mem_sub_mem_sq_of_mem_map
      (maximalIdeal_comap f).ge hres' (hmap ▸ ha)
    exact ⟨a + x, by simpa [sub_sub] using hx⟩

/-- **Unramified homomorphisms without residue field extension.** Let `B` be a formally unramified
`A`-algebra, where `A → B` is a local homomorphism of local rings which is surjective on residue
fields. Then `A → B` is surjective modulo `𝔪_B ^ 2`. No finiteness is assumed. -/
theorem exists_sub_mem_sq_of_formallyUnramified [Algebra A B] [IsLocalHom (algebraMap A B)]
    [Algebra.FormallyUnramified A B]
    (hres : Function.Surjective (ResidueField.map (algebraMap A B))) (b : B) :
    ∃ a, b - algebraMap A B a ∈ maximalIdeal B ^ 2 := by
  -- Over the residue field of `A`, the quotient `B ⧸ J` is a square-zero extension of its residue
  -- field, which splits. By uniqueness of lifts, `B → B ⧸ J` is the split projection `σ`.
  let J : Ideal B := (maximalIdeal A).map (algebraMap A B) ⊔ maximalIdeal B ^ 2
  let π : B →+* B ⧸ J := Ideal.Quotient.mk J
  let K : Ideal (B ⧸ J) := (maximalIdeal B).map π
  have hK : K ^ 2 = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact le_sup_right
  have : IsHausdorff K (B ⧸ J) := ⟨fun x hx ↦ by simpa [hK, SModEq.zero] using hx 2⟩
  let e : ResidueField A ≃+* ResidueField B :=
    .ofBijective (ResidueField.map (algebraMap A B)) ⟨RingHom.injective _, hres⟩
  have he (a : A) : e.symm (residue B (algebraMap A B a)) = residue A a :=
    e.symm_apply_eq.mpr (ResidueField.map_residue _ a).symm
  let τ : ResidueField A →+* B ⧸ J := Ideal.Quotient.lift (maximalIdeal A) (π.comp (algebraMap A B))
    fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha))
  have hτ (a : A) : τ (residue A a) = π (algebraMap A B a) := Ideal.Quotient.lift_mk ..
  let σ : B →+* B ⧸ J := τ.comp ((e.symm : ResidueField B →+* ResidueField A).comp (residue B))
  -- Every `b` has the residue of some `algebraMap A B a`, whose class modulo `J` is then `σ b`.
  have key (b : B) : ∃ a, b - algebraMap A B a ∈ maximalIdeal B ∧ σ b = π (algebraMap A B a) := by
    obtain ⟨a, ha⟩ := residue_surjective (e.symm (residue B b))
    have hb : residue B (algebraMap A B a) = residue B b := e.symm.injective (by rw [he, ha])
    exact ⟨a, by rw [← residue_eq_zero_iff, map_sub, hb, sub_self], by simp [σ, ← ha, hτ]⟩
  have hσ : π = σ := by
    refine Algebra.FormallyUnramified.ringHom_ext (R := A) (K := K) (RingHom.ext fun a ↦ ?_)
      fun b ↦ ?_
    · simp [σ, he, hτ]
    · obtain ⟨a, ha, hab⟩ := key b
      rw [hab, Ideal.Quotient.eq, ← map_sub]
      exact Ideal.mem_map_of_mem π ha
  obtain ⟨a, -, hab⟩ := key b
  rw [← hσ, Ideal.Quotient.eq] at hab
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hab
  obtain ⟨x, -, hx⟩ := Ideal.exists_mem_sub_mem_sq_of_mem_map
    (maximalIdeal_comap (algebraMap A B)).ge (fun b ↦ (key b).imp fun _ h ↦ h.1) hy
  refine ⟨a + x, ?_⟩
  have hsplit : b - algebraMap A B (a + x) = y - algebraMap A B x + z := by
    rw [map_add, ← sub_sub, ← hyz]
    ring
  exact hsplit ▸ add_mem hx hz

end IsLocalRing
