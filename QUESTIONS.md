# Questions to revisit

- How can the shortest-path program accept a custom source vertex and print all shortest distances from it?
- What are some complex, realistic uses of embedded Haskell inside Fixen programs?
- Revisit how `mlbs` relates to individual costs and incomparable Pareto cost pairs.
- How do we determine when a transformation needs its own Fixen phase?
- If a grammar is represented as seeded graph facts, how does the complete parser operate on those facts?
- Should Fixen process the whole indexed token stream internally, or should a Haskell driver feed one token at a time and request each derivative?
- Thought to revisit: names of intermediate parser nodes could be the rest of the production itself, with the seen symbols chopped off.
