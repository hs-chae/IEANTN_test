# Evidence and scope

* Proof.md uses the supplied unconditional occupancy assertion for all real y >= 11562 (nine primes in (y,1.01y]); neither the underlying sieve nor its analytic continuation is re-certified. No RH. Only the further asymptotic result uses additional prime distribution information: /papers/Dusart2018.txt, Corollary 5.2 display (5.3), including the lower endpoint 599, transcribed in the proof. Bibliography checked against /papers/catalogue.json and article heading; /papers/Dusart2018Corrigendum.txt concerns Theorem 3.5, not a replacement of this display. No other paper result used.
* Contributions here: a two-product exchange with a free integer multiplier avoiding all protected factors, the quantitative occupancy and multiplicity formulas, explicit parameter choices, and a matching asymptotic upper/lower estimate uniform in the protected set via a logarithmic size penalty. No priority claim. The zero limiting constant does not settle lower-order behavior. No threshold for asymptotic error terms is claimed.
* Pitfalls: a product trade alone need not approach L from below to relative precision 1/n. Extra removed primes buy room for rounding. The multiplier can share factors with either product; treating sigma as multiplicative there would be invalid. Only monotonicity of sigma(b)/b under divisibility is used. An initial weakened K=8 test with v=9 failed the capacity assertion (66 available versus 67 needed); v=10 repairs it.

## Replay

In /work, no build or installs:

    /usr/bin/python3 check.py > replay.txt
    diff -u results.txt replay.txt

Run with assertions enabled. This is ordinary exact computational evidence, not formal verification. The final script ran successfully. At n=133679844 the floors of (3) for the six-prime benchmark, weakened K=8 test and twelve-prime extension were respectively 33, 28 and 30; floors of (2) divided by n squared (division before flooring) were 3246662984, 43582864080 and 84265014. All calculations use integers and exact fractions. The positive parenthesis in (3) makes the threshold its worst case here, and the normalized counts increase by the explicit power law.

For each of three n and four protection patterns the script also constructs a compressed witness. Integer square root after flooring the squared endpoint gives the exact floor, and trial division through the integer square root excludes every composite by its smaller factor. The lists use the first nine primes per lower interval and largest 81 in the upper union; after filtering, take the first 138 and 75 respectively. Starting at floor((D-1)/P), descending finds a permitted multiplier (at worst 1); assertions check the window and coprimality. The exact product lower bound compares F before multiplying by a and includes the full size ratio afterward, hence certifies the witness without expanding L. All twelve scaled lower gains had floor 42 or 44. These samples include protection of 2 and a prime beyond n. They do not substitute for the uniform proof.
