# Order Theory Quick Reference

## Concept map

```mermaid
flowchart TD
    R[Binary relation]
    P[Preorder<br/>reflexive + transitive]
    O[Partial order / poset<br/>+ antisymmetric]
    T[Total order<br/>+ every pair comparable]
    L[Lattice<br/>every pair has meet + join]
    C[Complete lattice<br/>every subset has meet + join]

    R --> P
    P --> O
    O -->|add comparability| T
    O -->|add pairwise meet and join| L
    T -.->|implies| L
    L -->|extend from pairs to all subsets| C
```

The dashed arrow means every total order is also a lattice: comparable pairs
always have a minimum and maximum. Totality does not imply completeness.

```text
Binary relation
└── Preorder
    │   reflexive + transitive
    │
    └── Partial order (poset)
        │   preorder + antisymmetric
        │
        ├── General partial order
        │   Some pairs may have no meet or join.
        │
        └── Lattice
            │   Every pair has a meet and a join.
            │
            ├── Total order
            │   Every pair is directly comparable.
            │   Example: the integers under ordinary ≤.
            │
            └── Complete lattice
                Every subset has a meet and a join,
                including empty and infinite subsets.
```

`Total order` and `complete lattice` describe different extra properties. A
lattice can be total, complete, both, or neither.

## Properties of an order

For an order relation `≤`:

- **Reflexive:** `a ≤ a`.
- **Transitive:** if `a ≤ b` and `b ≤ c`, then `a ≤ c`.
- **Antisymmetric:** if `a ≤ b` and `b ≤ a`, then `a = b`.
- **Total:** either `a ≤ b` or `b ≤ a` for every pair `a`, `b`.

A **partial order** requires the first three. It is called partial because some
pairs may be incomparable.

Example: under subset inclusion, `{a}` and `{b}` are incomparable because
neither is a subset of the other.

## Bounds

Given two values `a` and `b`:

- `x` is a **lower bound** when `x ≤ a` and `x ≤ b`.
- `x` is an **upper bound** when `a ≤ x` and `b ≤ x`.
- The **meet** `a ∧ b` is their greatest lower bound.
- The **join** `a ∨ b` is their least upper bound.

For ordinary integer order:

```text
meet(4, 6) = min(4, 6) = 4
join(4, 6) = max(4, 6) = 6
```

In a general partial order, there may be several incomparable **maximal lower
bounds** instead of one greatest lower bound. Fixen calls the function that
returns them `mlbs`.

## Lattice versus complete lattice

A **lattice** guarantees a meet and join for every *pair* of elements.

A **complete lattice** guarantees a meet and join for *every subset*: empty,
singleton, finite, or infinite.

The integers are a lattice because every pair has a minimum and maximum. They
are not a complete lattice because the set of all integers has no upper bound
inside the integers. `+∞` does not count because it is not an integer.

The power set of any set, including an infinite set, is a complete lattice
under subset inclusion:

```text
meet = intersection
join = union
```

## Fixen connection

For shortest paths, Fixen reverses ordinary numeric order:

```fixen
lat Cost where
  type = Int
  leq  = (>=)
  join = min
  meet = max
```

Under this order, a smaller cost is considered better/higher:

```text
8 `leq` 5  =  8 >= 5  = True
```

Therefore the cost `5` subsumes the worse cost `8`, and `join = min` selects
the better of competing costs.

For a partial order, Fixen uses `mlbs` rather than a single `meet`:

```fixen
partial ord Cost where
  type = Int
  leq  = (>=)
  mlbs = costMlbs
```

`mlbs` returns a list because a partial order can have multiple incomparable
maximal lower bounds.
