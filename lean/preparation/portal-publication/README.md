# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does circuit authorization imply recovery for simple graph states? (Ganguly, Problem 2)

## Original statement

    Let \(G\) be a finite simple graph with \(n\) vertices and let \(d\) be a dealer vertex. Write \(L(G)\) for the binary Lagrangian matroid represented by \([I_n\mid M]\), where \(M\) is the adjacency matrix over \(\mathbb F_2\). For each admissible circuit meeting \(\{d,d^*\}\), identify each vertex label with its starred copy and remove \(d\) from the resulting support. Let \(\Gamma^{\rm circ}_{L(G),d}\) be the upward closure of these player supports on \(V(G)\setminus\{d\}\).
    
    Suppose this family is a quantum access structure. Must every \(A\in\Gamma^{\rm circ}_{L(G),d}\) admit a single completely positive trace-preserving recovery map \(R_A\) for the dealer-slice encoding \(V_d\) of the binary graph state, so that
    \[
     R_A\!\left(\operatorname{Tr}_{V(G)\setminus(A\cup\{d\})}(V_d\rho V_d^\dagger)\right)=\rho
     \quad\text{for every }\rho\in M_2(\mathbb C)?
    \]
    Equivalently, does \(\Gamma^{\rm circ}_{L(G),d}\subseteq\Gamma^{\rm rec}_{d}\) hold for every such graph and dealer?

## Source or original work

    Sayantan Ganguly, Symplectic Matroids, Stabilizer Codes, and Quantum Secret-Sharing, arXiv:2611.27300v2 (2026). Section VI, Problem 2 (printed p. 22). Definition 3, Theorem 5 and Proposition 8(3) specify the circuit family and encoding.

## Definitions and assumptions

    The circuit family must be nonempty, and any two members, including two copies of the same member, must intersect. It is monotone on the player set by construction. The family is formed from circuits of \([I_n\mid M]\) with at most one column from each pair. The access hypothesis forces \(d\) to have a neighbour, since an isolated dealer's singleton circuit has empty player support. Thus the dealer is surjective, as in Corollary 5. If \(\lvert G\rangle\) is the graph state, the encoding is \(V_d\lvert s\rangle=\sqrt{2}(\langle s\rvert_d\otimes I)\lvert G\rangle\) for \(s\in\{0,1\}\). The recovery channel may depend on \(G,d,A\) and must work on the whole logical matrix algebra.
