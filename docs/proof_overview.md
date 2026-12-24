# Proof Overview

## 1. Split- and Ramified-Prime RM Collapse (`HilbertSplitRM.lean`)

When a genus-2 Jacobian $J_C/\mathbb{F}_q$ with Real Multiplication by $\mathcal{O}_K = \mathbb{Z}[\omega]/(\omega^2 - t\omega + n)$ has prime order $\ell \approx q^2$, the cyclic torsion group $J_C(\mathbb{F}_q)[\ell]$ is 1-dimensional over $\mathbb{F}_\ell$. Thus $\omega$ acts as a scalar $\lambda_1 \in \mathbb{F}_\ell$ with $\lambda_1^2 - t\lambda_1 + n \equiv 0 \pmod{\ell}$, so $(\ell) = \mathfrak{l}_1 \mathfrak{l}_2$ splits or ramifies.

Replacing integer matrices $M^\top M = \ell I_4$ by left Hamilton quaternion matrices $M_\varpi = L_{\mathcal{O}_K}(q_0, q_1, q_2, q_3)$ with $\sum q_i^2 = c_D \varpi$ ($\varpi \gg 0$ totally positive generating $\mathfrak{l}_1$ up to small cofactor $c_D$) yields:
- $M_\varpi M_\varpi^\top = (c_D \varpi) I_4$ over $\mathcal{O}_K$;
- $M_{\bmod \mathfrak{l}_1} M_{\bmod \mathfrak{l}_1}^\top = 0$ over $\mathbb{F}_\ell$;
- Annihilation of the conjugate factor $J_C[\mathfrak{l}_2]$, eliminating the $\ell^2$-coset remainder from a **single** cyclic input $\langle P_1 \rangle \subset J_C[\mathfrak{l}_1]$;
- Exact decoupling of the 4-fold genus-2 Riemann theta sum on $\Omega' = R_{c_D\varpi}\Omega \in \mathbb{H}_2$ (verified to $1.539 \times 10^{-14}$ relative error);
- Blind secret recovery in $\mathbb{F}_\ell$ via split auxiliary primes $(r) = \mathfrak{r}_1 \mathfrak{r}_2$, closed-form conjugate-eigenspace decoding of $F(\mu) = A + \mu B$, balanced CRT, and 9-node interpolation of $(e_2(T), e_3(T), e_4(T))$.

## 2. Anti-Commuting Frobenius-Twist Collapse (`FrobeniusTwistGLS.lean`)

If $\psi$ anti-commutes with $\mathbb{F}_q$-Frobenius ($\pi_q \psi = -\psi \pi_q$) and $P_1 \in \ker(\pi_q - 1)$ with $\psi(P_1) \ne 0$:
1. Adding and subtracting $a P_1 + b \psi(P_1) = 0$ and its $\pi_q$-image $a P_1 - b \psi(P_1) = 0$ proves linear independence over any field with $\operatorname{char} \ne 2$.
2. Galois equivariance gives $q\,\omega(P_1, \psi(P_1)) = \omega(\pi_q P_1, \pi_q \psi(P_1)) = -\omega(P_1, \psi(P_1))$, so $(q + 1)\,\omega(P_1, \psi(P_1)) = 0$. For prime $\ell > q + 1$, $\omega(P_1, \psi(P_1)) = 0$ automatically.
3. For Rosati-symmetric $\psi$ over $\mathbb{Z}$, $E(u, \psi u) = E(\psi u, u) = -E(u, \psi u) \implies E(u, \psi u) = 0$.

## 3. Quartic-CM Single-Surface $J_C^2$ Collapse (`QuarticCMSingleSum.lean`)

For a CM ring $R$ with involution $a \mapsto a^*$, the $2 \times 2$ unitary matrix $M_2(u, v) = \begin{pmatrix} u & v \\ -v^* & u^* \end{pmatrix}$ satisfies $M_2^\dagger M_2 = (u u^* + v v^*) I_2$, shrinking the ambient abelian scheme from $J_C^4$ (8D) to $J_C^2$ (4D). Its invariants $(\tilde{A}, \tilde{B}) = (u u^* - v v^*, u v^*)$ satisfy:
- $\tilde{A}^2 + 4\tilde{B}\tilde{B}^* = (u u^* + v v^*)^2$;
- Invariance under $(u, v) \mapsto (\zeta u, \zeta v)$ for all $\zeta \zeta^* = 1$;
- Exact linear recovery $x = -\varphi_1(\tilde{A})(2\varphi_1(\tilde{B}^*))^{-1}$.

## 4. Generic Albert Type-I Dichotomy (`GenericAlbertDichotomy.lean`)

- Any linear map $T: F^m \to F^m$ factoring through a $\le 2$-dimensional subspace has $\operatorname{finrank}(\ker T) \ge m - 2$, giving residual dimension $\ge 2(m - 2)(g - 1) \ge 2$ for $g \ge 2, m \ge 3$.
- The intrinsic Frobenius–Verschiebung order $\mathbb{Z}[\pi_q + \widehat{\pi}_q]$ suffers both an even-$a_1$ parity obstruction and a $\Delta_+ / 2$ discriminant trace floor, with total positivity forced by Weil's bound $|\eta| \le 2\sqrt{q}$.
- Pairs $(r + u, -a \cdot u) \in V \times V^4$ with $\sum_{i=1}^4 a_i^2 = -1$ form an isotropic completion for bicyclic subgroup membership tests.
