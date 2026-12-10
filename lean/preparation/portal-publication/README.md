# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Johnston–Rumynin Conjecture 9 on semiperfectness of localized group algebras

## Original statement

    For every finite group $G$ and every prime $p$, the group algebra $\mathbb{Z}_{(p)}G$ is semiperfect if and only if the positive image of the decomposition map contains the positive image of the Cartan map.
    
    $$\alpha\bigl(G^+(\mathbb{Q}G)\bigr)\supseteq\beta\bigl(K^+(\mathbb{F}_pG)\bigr).$$

## Source or original work

    Dylan Johnston and Dmitriy Rumynin, On a question by Roggenkamp about group algebras, arXiv:2507.21316v2 (October 2025). Journal DOI 10.1016/j.jalgebra.2025.09.014. Introduction, Conjecture 9, printed and PDF p. 3, immediately after display (3).

## Definitions and assumptions

    Here $\mathbb{Z}_{(p)}$ is the localization of $\mathbb{Z}$ at $(p)$, with fraction field $\mathbb{Q}$ and residue field $\mathbb{F}_p$. For a ring $R$, $G(R)$ is the Grothendieck group of finitely generated left modules, with the short exact sequence relations, and $K(R)$ is the Grothendieck group of finitely generated projective left modules. The superscript $+$ denotes the submonoid of nonnegative sums of module classes.
    
    The decomposition map $\alpha$ takes the class of a rational representation to the class obtained by reducing a $G$-stable $\mathbb{Z}_{(p)}$-lattice modulo $p$. The Cartan map $\beta$ sends a projective module's class to its class in $G(\mathbb{F}_pG)$. Equivalently, for every finitely generated projective $\mathbb{F}_pG$-module $P$, there is a $G$-stable finite free $\mathbb{Z}_{(p)}$-lattice $L$ with $[\mathbb{F}_p\otimes_{\mathbb{Z}_{(p)}} L]=[P]$ in $G(\mathbb{F}_pG)$.
    
    By Proposition 7(2) and Proposition 1.4, semiperfectness of $\mathbb{Z}_{(p)}G$ is equivalent to every idempotent in $\mathbb{F}_pG$ lifting to an idempotent in $\mathbb{Z}_{(p)}G$.
