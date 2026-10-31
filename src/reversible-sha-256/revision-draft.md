# Revision draft: *The Reversible Heart of SHA-256*

Drop-in text for the proof of Proposition 1 and for §4, plus the few edits elsewhere that keep the
paper consistent with the new §4. Math is in LaTeX. Equation and reference numbers continue the
paper's own.

---

## 1. Proposition 1: replacement proof

*Proof.* Write $G$ for the map defined by (2.8)–(2.12).

*At most one preimage.* Suppose $F_{W_t,K_t}(S) = S'$. By (1.7), six words of $S$ are shifted
words of $S'$, as in (2.8). With $a, b, c$ known, (1.6) fixes $T_2 = \widehat{T}_2$. Then
$a' = T_1 \boxplus T_2$ fixes $T_1 = \widehat{T}_1$, $e' = d \boxplus T_1$ fixes $d$, and (1.5)
fixes $h$ as in (2.12). So $S = G(S')$.

*At least one preimage.* Given any $S'$, let $S = G(S')$. Substituting the recovered $a, b, c$
into (1.6) gives $T_2 = \widehat{T}_2$. Substituting $e, f, g$ and the recovered $h$ into (1.5)
gives $T_1 = \widehat{T}_1$, by the construction of (2.12). Hence $T_1 \boxplus T_2 = a'$ by
(2.10) and $d \boxplus T_1 = e'$ by (2.11), and the other six output words follow from (1.7). So
$F_{W_t,K_t}(S) = S'$.

Every output state has exactly one preimage, so $F_{W_t,K_t}$ is a bijection with inverse $G$.
$\square$

---

## 2. §4: replacement

### 4 Why this does not reverse the hash

The apparent paradox disappears once we say what an attacker knows and what they must find.

*Figure caption (replaces "A round can be reversed only when its $W_t$ is supplied."):*
Any chosen $W$ can be run backward. The hard part is choosing $W$.

#### 4.1 The 64-round chain is a block cipher

The map $P_W$ of (2.13) is a block cipher: a family of permutations of a 256-bit block, selected
by a key. The key is the 512-bit message block, which the message schedule expands into
$W_0, \dots, W_{63}$. This cipher has a name, SHACAL-2, and was submitted to the NESSIE project as
a block cipher in its own right [4]. Its decryption is exactly the inverse of §2. A block cipher
must be invertible, so the reversibility of the rounds is no accident of SHA-256. MD5 and SHA-1
are built the same way.

The first sixteen schedule words are the padded block itself, and all later words are derived
from them [1]. To know the key is to know the message. Inverting $P_W$ with a known $W$ is
therefore not a way of discovering an unknown message.

#### 4.2 Both ends are known; the key is not

For a one-block message, the initial state $H^{(0)} = \mathrm{IV}$ is public, and the digest is

$$D = H^{(0)} \boxplus P_{W(M)}\big(H^{(0)}\big), \tag{4.14}$$

where $\boxplus$ is applied word by word. Subtracting the IV from $D$ gives the final working state
outright:

$$P_{W(M)}(\mathrm{IV}) = D \boxminus \mathrm{IV}. \tag{4.15}$$

This step needs no candidate message. An attacker who wants a one-block preimage therefore knows
*both* ends of the 64-round chain, and can run the chain forward or backward for any $W$ they
like. What they lack is the key: they must find a padded block $M$ that satisfies (4.15). This is
key recovery for SHACAL-2 from one known plaintext–ciphertext pair.

The inverse rounds do not help with that search. For a chosen $W$, running backward from
$D \boxminus \mathrm{IV}$ gives the starting state $P_W^{-1}(D \boxminus \mathrm{IV})$. Unless $W$
is one of the correct keys, nothing makes that state equal the IV. If SHACAL-2 behaves like an
ideal cipher, each guess succeeds with probability about $2^{-256}$, and generic search costs about
$2^{256}$ evaluations. The reversibility of the rounds was never the obstacle. Finding the key is.

#### 4.3 What the feed-forward is for

For a message of several blocks, the chaining relation is

$$H^{(i)} = H^{(i-1)} \boxplus P_{W(M^{(i)})}\big(H^{(i-1)}\big). \tag{4.16}$$

The addition of $H^{(i-1)}$ after the rounds is the Davies–Meyer feed-forward [5]. It is what keeps
the reversible core from making the hash reversible.

Without the feed-forward, each compression step would be $H^{(i)} = P_{W(M^{(i)})}(H^{(i-1)})$. An
attacker could choose any final block and run backward from $D$, which gives a pseudo-preimage (a
chaining value and a block that hash to $D$) for free. Two-block preimages would then fall to a
meet-in-the-middle search: run about $2^{128}$ first blocks forward from the IV, run about $2^{128}$
correctly padded final blocks backward from $D$, and look for a common chaining value. That costs
about $2^{128}$ time and memory instead of $2^{256}$.

With the feed-forward, stepping backward through (4.16) means solving
$H \boxplus P_W(H) = H^{(i)}$ for $H$. Unlike $P_W$, the map $H \mapsto H \boxplus P_W(H)$ has no
reason to be a permutation, and no efficient way to invert it is known.

The reversible core still leaves a visible trace. Choose any block $M$ and let
$H = P_{W(M)}^{-1}(0)$, the state that the 64 rounds send to zero. Then

$$H \boxplus P_{W(M)}(H) = H \boxplus 0 = H, \tag{4.17}$$

so $H$ is a fixed point of the compression function for that block. Every block has one, and the
inverse rounds compute it in 64 steps. This does not give preimages. To reach the fixed point from
the IV, one would need $P_{W(M)}(\mathrm{IV}) = 0$, that is, a one-block message whose digest is
the IV. That is itself a preimage problem.

#### 4.4 Reversibility in published attacks

Published preimage attacks on step-reduced SHA-256 use the inverse of §2 directly. They split the
steps into two chunks, compute one chunk forward and the other backward with (2.8)–(2.12), and look
for a match where the chunks meet. Meet-in-the-middle attacks of this kind reach 43 of the 64 steps
[6]. Biclique attacks reach 45 steps for preimages, and 52 steps for pseudo-preimages of the
compression function [7]. All of these cost only slightly less than the generic $2^{256}$, and none
reaches the full 64 steps. Reversibility is a real tool for the cryptanalyst; it is not enough on
its own.

#### 4.5 Recovering the message versus finding a preimage

"Reversing a hash" can mean two different things.

*Recovering the message.* Even among messages of exactly 55 bytes, there are $2^{440}$
possibilities, all of which fit in one padded block. SHA-256 produces only $2^{256}$ possible
digests. By the pigeonhole principle, at least one digest corresponds to at least $2^{184}$
distinct 55-byte messages. A digest therefore cannot in general identify *the* message. This is an
information-theoretic limit, and no algorithm, fast or slow, gets around it.

*Finding a preimage.* An attacker who wants *some* message with digest $D$ is not hindered by this
limit. The many messages that share a digest are many correct keys for the search of §4.2. Whether
one of them can be found efficiently is a computational question. That SHA-256 resists it is a
cryptographic security assumption, supported by the analysis of §4.4, and not a theorem established
by the counting argument.

> **Two meanings that must not be confused.** The round inverse is an efficient algorithm *given*
> $W$. Recovering *the* message from a digest is impossible in general, because many messages
> share each digest. Finding *any* message with a given digest is a search for a key that links two
> known states, and no efficient method is known for full SHA-256.

---

## 3. Consistency edits elsewhere

**Abstract, last two sentences.** Replace "It then explains why conditional round reversibility
does not imply … *information loss at the hash interface*." with:

> It then identifies the 64-round chain as the block cipher SHACAL-2 and explains why its
> invertibility does not give preimages: an attacker knows both ends of the chain but not the key
> that links them, and the Davies–Meyer feed-forward blocks the obvious way around this. The result
> is an instructive separation between *invertible computation*, *unknown keys*, and *information
> loss at the hash interface*.

**§5, "Three levels of reversibility", Hash interface row.** Replace with:

> Many messages share each 256-bit digest. Finding one of them means finding a key that links two
> known states; the state inverse does not supply it.

**§6, first paragraph of the Conclusion.** Replace with:

> SHA-256 has not secretly become reversible. Its compression function wraps a precisely
> reversible 256-bit core, the block cipher SHACAL-2, in a Davies–Meyer feed-forward. Six register
> shifts preserve most of the state, while two modular additions retain enough structure to
> reconstruct the overwritten words. The 64-round chain is therefore a permutation for every fixed
> message schedule. But the schedule is the key, and the key is the message an attacker is looking
> for. Knowing both ends of the chain does not reveal a key that links them, the feed-forward stops
> the inverse rounds from stepping backward through the hash, and the message-to-digest map cannot
> be injective.

The second paragraph of the Conclusion can stay as it is.

---

## 4. Small fixes

- **§1 and Proposition 1:** write $(\mathbb{Z}/2^{32}\mathbb{Z})^8$ instead of
  $\mathbb{Z}/2^{32}\mathbb{Z}^8$ (three places), and $(\mathbb{Z}/2^{32}\mathbb{Z})^2$ for the pair
  $(W_t, K_t)$.
- **§1 notation:** after "Bitwise XOR is denoted $\oplus$;", add "$\wedge$ and $\neg$ denote
  bitwise AND and NOT;".
- **Reference [1]:** §3 cites [1] for $K_0$ and for the padded word $W_0$, so cite
  §§4.1.2, 4.2.2, 5.1.1, 5.3.3, 6.2.2.

---

## 5. New references

[4] H. Handschuh and D. Naccache. *SHACAL.* Submission to the NESSIE project, 2000.

[5] B. Preneel, R. Govaerts, and J. Vandewalle. "Hash Functions Based on Block Ciphers: A Synthetic
Approach." *CRYPTO '93*, LNCS 773, pp. 368–378, 1994.

[6] K. Aoki, J. Guo, K. Matusiewicz, Y. Sasaki, and L. Wang. "Preimages for Step-Reduced SHA-2."
*ASIACRYPT 2009*, LNCS 5912, pp. 578–597, 2009.

[7] D. Khovratovich, C. Rechberger, and A. Savelieva. "Bicliques for Preimages: Attacks on
Skein-512 and the SHA-2 Family." *FSE 2012*, LNCS 7549, 2012. IACR ePrint 2011/286.
