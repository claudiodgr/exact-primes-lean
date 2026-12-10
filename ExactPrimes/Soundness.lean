module

public import ExactPrimes.SmallTable
public import ExactPrimes.Bounds

/-!
# Certificato, verificatore e correttezza incondizionata di `B(n)`

* `chainOK`, `verifyCert`: il verificatore indipendente del paper (passo 5 della dimostrazione):
  controlla i 14 anelli fissi del seme a partire da 5 e poi gli anelli registrati `(p, k, a)`,
  ciascuno con una sola base.
* `verifyCert_sound`: se il verificatore accetta, `q` è un primo di esattamente `n` bit.
  **Senza usare `H_seed`**: l'unico fatto esterno usato è che 5 è primo.
* `Bcert_verifies`: il certificato restituito da `B(n)` (per `n ≥ 127`) supera sempre il
  verificatore.
* `B_sound`: qualunque cosa `B n` restituisca, per `n ≥ 2`, è un primo di esattamente `n` bit.

`H_seed` serve solo a garantire che `B n ≠ none` (`Completeness.lean`).
-/

@[expose] public section

namespace ExactPrimes

theorem findBase_some {bases : List ℕ} {p k a : ℕ} (h : findBase bases p k = some a) :
    cert22 p k a = true := by
  simpa using List.find?_some h

theorem scan_some {bases : List ℕ} {p : ℕ} : ∀ {c lo k a : ℕ},
    scan bases p lo c = some (k, a) → lo ≤ k ∧ k < lo + c ∧ cert22 p k a = true
  | 0, lo, k, a, h => by simp [scan] at h
  | c + 1, lo, k, a, h => by
    rw [scan] at h
    split at h
    · rename_i a' hfb
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨le_rfl, by omega, findBase_some hfb⟩
    · have := scan_some h
      exact ⟨by omega, by omega, this.2.2⟩

/-! ### Certificato e verificatore -/

/-- Una lista di terne `(p, k, a)` è una catena valida da `s` a `e`: ogni anello parte dal primo
raggiunto dal precedente e supera `linkCheck`. -/
def chainOK : ℕ → List (ℕ × ℕ × ℕ) → ℕ → Bool
  | s, [], e => s == e
  | s, (p, k, a) :: rest, e => (s == p) && linkCheck p k a && chainOK (2 * k * p + 1) rest e

/-- **Verificatore del certificato.** Controlla la catena fissa del seme a partire da 5, la
catena registrata `cert` dal seme fino a `q`, e che `q` abbia esattamente `n` bit. -/
def verifyCert (n q : ℕ) (cert : List (ℕ × ℕ × ℕ)) : Bool :=
  chainCheck 5 seedChain && chainOK (chainEnd 5 seedChain) cert q &&
    decide (2 ^ (n - 1) ≤ q) && decide (q < 2 ^ n)

theorem chainOK_sound : ∀ {l : List (ℕ × ℕ × ℕ)} {s e : ℕ}, s.Prime →
    chainOK s l e = true → e.Prime
  | [], s, e, hs, h => by
    simp only [chainOK, beq_iff_eq] at h
    exact h ▸ hs
  | (p, k, a) :: rest, s, e, hs, h => by
    simp only [chainOK, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hl⟩, hr⟩ := h
    exact chainOK_sound (prime_of_linkCheck hs hl) hr

theorem chainOK_append : ∀ {l : List (ℕ × ℕ × ℕ)} {s p k a : ℕ}, chainOK s l p = true →
    linkCheck p k a = true → chainOK s (l ++ [(p, k, a)]) (2 * k * p + 1) = true
  | [], s, p, k, a, h, hl => by
    simp only [chainOK, beq_iff_eq] at h
    subst h
    simp [chainOK, hl]
  | (p', k', a') :: rest, s, p, k, a, h, hl => by
    simp only [chainOK, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hl'⟩, hr⟩ := h
    simp only [List.cons_append, chainOK, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨trivial, hl'⟩, chainOK_append hr hl⟩

/-- **Teorema 1, verifica del certificato (incondizionata).** Se il verificatore accetta la
terna `(n, q, cert)`, allora `q` è primo e `2^(n-1) ≤ q < 2^n`. -/
theorem verifyCert_sound {n q : ℕ} {cert : List (ℕ × ℕ × ℕ)} (h : verifyCert n q cert = true) :
    q.Prime ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n := by
  simp only [verifyCert, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hseedc, hch⟩, hlo⟩, hhi⟩ := h
  exact ⟨chainOK_sound (prime_chainEnd (by norm_num) hseedc) hch, hlo, hhi⟩

/-! ### Il certificato prodotto da `B(n)` supera il verificatore -/

theorem seed_pos : 0 < seed := by decide +kernel

/-- La fase 1 registra una catena valida, resta sopra il seme e si ferma sopra `L`. -/
theorem climb_chain {Lb s0 : ℕ} : ∀ {fuel p : ℕ} {acc : List (ℕ × ℕ × ℕ)} {p' : ℕ}
    {chain : List (ℕ × ℕ × ℕ)}, seed ≤ p → chainOK s0 acc.reverse p = true →
    climb Lb fuel p acc = some (p', chain) → chainOK s0 chain p' = true ∧ seed ≤ p' ∧ Lb ≤ p'
  | 0, p, acc, p', chain, _, _, h => by simp [climb] at h
  | fuel + 1, p, acc, p', chain, hseed, hc, h => by
    rw [climb] at h
    split_ifs at h with hL
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hc, hseed, hL⟩
    · split at h
      · rename_i k a hs
        obtain ⟨hk1, hk2, hcert⟩ := scan_some hs
        have hk2' : k < 1 + Nat.size p ^ 2 := hk2
        have h2k : 2 * k < p := two_mul_lt_of_le_sq hseed (by omega)
        have hlink : linkCheck p k a = true := linkCheck_iff.2 ⟨by omega, h2k, hcert⟩
        have hpk : p ≤ 2 * k * p := by nlinarith
        refine climb_chain (by omega) ?_ h
        rw [List.reverse_cons]
        exact chainOK_append hc hlink
      · simp at h

/-- L'anello di atterraggio è valido e cade esattamente su `n` bit. Qui si vede che anche in
fase 2 vale sempre `2k < p`, perché `2k < 4D < L ≤ p`. -/
theorem landing_link {n p k a : ℕ} (hn : 127 ≤ n) (hL : L n ≤ p)
    (h : landing n p = some (k, a)) :
    linkCheck p k a = true ∧ 2 ^ (n - 1) ≤ 2 * k * p + 1 ∧ 2 * k * p + 1 < 2 ^ n := by
  have h4D := four_D_lt_L hn
  have hp0 : 0 < p := by omega
  have hA0 : 0 < 2 ^ (n - 2) := by positivity
  have hpowA : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpown : 2 ^ n = 4 * 2 ^ (n - 2) := by
    have hn2 : n = (n - 2) + 2 := by omega
    conv_lhs => rw [hn2]
    rw [pow_add]
    ring
  unfold landing at h
  obtain ⟨hk1, hk2, hcert⟩ := scan_some h
  -- `k ≥ ⌈2^(n-2) / p⌉`, quindi `k p ≥ 2^(n-2)`
  have hA : 2 ^ (n - 2) ≤ k * p := by
    by_contra hlt
    have h1 : k * p + p ≤ 2 ^ (n - 2) + p - 1 := by omega
    have h2 : k + 1 ≤ (2 ^ (n - 2) + p - 1) / p := by
      rw [Nat.le_div_iff_mul_le hp0]
      linarith
    omega
  -- `k ≤ ⌊(2^(n-1) - 1) / p⌋`, quindi `k p ≤ 2^(n-1) - 1`
  have hk3 : k ≤ (2 ^ (n - 1) - 1) / p := by
    have := Nat.min_le_left ((2 ^ (n - 1) - 1) / p) ((2 ^ (n - 2) + p - 1) / p + bit p ^ 2)
    omega
  have hkp : k * p ≤ 2 ^ (n - 1) - 1 := (Nat.le_div_iff_mul_le hp0).1 hk3
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by
    rintro rfl
    omega)
  -- `2k < 4D < L ≤ p`
  have hAD : 2 ^ (n - 2) ≤ D n * p :=
    (le_D_mul_L (n := n) (by omega)).trans (Nat.mul_le_mul_left _ hL)
  have hkD : k < 2 * D n := by
    have hlt : k * p < 2 * D n * p := by
      have e7 : 2 * D n * p = 2 * (D n * p) := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_right hlt
  have e : 2 * k * p = 2 * (k * p) := by ring
  exact ⟨linkCheck_iff.2 ⟨hk0, by omega, hcert⟩, by omega, by omega⟩

/-- **Il certificato di `B(n)` è sempre valido** (`n ≥ 127`, senza usare `H_seed`). -/
theorem Bcert_verifies {n q : ℕ} {cert : List (ℕ × ℕ × ℕ)} (hn : 127 ≤ n)
    (h : Bcert n = some (q, cert)) : verifyCert n q cert = true := by
  unfold Bcert at h
  split at h
  · simp at h
  · rename_i p chain hc
    split at h
    · simp at h
    · rename_i k a hl
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hch, -, hLp⟩ :=
        climb_chain (s0 := seed) (acc := []) le_rfl (by simp [chainOK]) hc
      obtain ⟨hlink, hlo, hhi⟩ := landing_link hn hLp hl
      simp only [verifyCert, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨seedChain_check, ?_⟩, hlo⟩, hhi⟩
      rw [seedChain_end]
      exact chainOK_append hch hlink

/-- Correttezza incondizionata dei passi 2–4 (`n ≥ 127`). -/
theorem Blarge_sound {n q : ℕ} (hn : 127 ≤ n) (h : Blarge n = some q) :
    q.Prime ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n := by
  simp only [Blarge, Option.map_eq_some_iff] at h
  obtain ⟨⟨q', cert⟩, hB, rfl⟩ := h
  exact verifyCert_sound (Bcert_verifies hn hB)

/-- **Teorema 1, parte incondizionata.** Per ogni `n ≥ 2`, se `B n` restituisce `q`, allora `q`
è primo e ha esattamente `n` bit: `2^(n-1) ≤ q < 2^n`. -/
theorem B_sound {n q : ℕ} (hn : 2 ≤ n) (h : B n = some q) :
    q.Prime ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n := by
  unfold B at h
  split_ifs at h with h126
  · simp only [Option.some.injEq] at h
    subst h
    exact q_spec n hn h126
  · exact Blarge_sound (by omega) h

end ExactPrimes
