# make check      run every check and compare its output with the saved one (about 30 seconds); -j is allowed
# make paper      compile the paper with tectonic (optional)
# make lean-data  compare the data files of the Lean project with the three certificates (Python only, about a second)
# make lean       lean-data, then build the Lean project and compare the list of axioms with the saved one. Not part of
#                 make check. Needs elan and first downloads the compiled Mathlib (several GB); see lean/README.md.
#                 make lean CACHE=true skips the download, if Mathlib is already there.
# Every recipe writes to out/ and never changes a saved output. A difference stops make with an error.
PY = python3
NODE = node
CACHE = lake exe cache get
SHELL = /bin/sh
G = gadget
P = partitions
CHECKS = gadget1 gadget2 broken chain part1169 part92 part68 numbers
.PHONY: check paper lean lean-data $(CHECKS)
check: $(CHECKS)
	@echo ALL CHECKS PASSED
out:
	mkdir -p out

# --- Theorem 1: the gadgets (two programs, written separately), a test of both, the inequalities of Sections 2 and 3
gadget1: | out
	$(PY) $(G)/check_gadget.py > out/check_gadget.txt
	cmp out/check_gadget.txt $(G)/results/check_gadget.txt
gadget2: | out
	$(PY) $(G)/check_gadget_second.py > out/check_gadget_second.txt
	cmp out/check_gadget_second.txt $(G)/results/check_gadget_second.txt
broken: | out
	$(PY) $(G)/test_broken.py > out/test_broken.txt
	cmp out/test_broken.txt $(G)/results/test_broken.txt
chain: | out
	$(PY) $(G)/check_chain.py > out/check_chain.txt
	cmp out/check_chain.txt $(G)/results/check_chain.txt

# --- Theorem 2: the partitions, two programs each
part1169 part92 part68: part%: | out
	$(PY) $(P)/check_first.py $(P)/cert_$*.json > out/first_$*.txt
	cmp out/first_$*.txt $(P)/results/first_$*.txt
	$(NODE) $(P)/check_second.js $(P)/cert_$*.json > out/second_$*.txt
	cmp out/second_$*.txt $(P)/results/second_$*.txt

# --- the numbers and tables of the paper against the saved outputs and the certificate
numbers:
	$(PY) numbers_check.py

paper:
	cd paper && tectonic optimal-aspect-ratio-square.tex

lean-data:
	$(PY) lean/gen/mk_data.py --check
lean: lean-data | out
	cd lean && $(CACHE)
	cd lean && lake build > ../out/lean_build.txt 2>&1 || { tail -40 ../out/lean_build.txt; exit 1; }
	grep 'depends on axioms' out/lean_build.txt | sed "s/^[^']*//" | LC_ALL=C sort > out/lean_axioms.txt
	cmp out/lean_axioms.txt lean/results/axioms.txt
	@echo LEAN BUILD PASSED
