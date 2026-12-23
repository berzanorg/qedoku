#include <cstddef>

#include "fsss.cc"

#ifdef BENCH_HAS_FSSS2
#include "fsss2.h"

extern "C" size_t bench_solve_fsss2(const char *zero_based_puzzle, size_t limit, char *out) {
    if (limit == 1) {
        getAnySolution solver;
        return (size_t)solver.solve(zero_based_puzzle, out);
    }
    getSingleSolution solver;
    return (size_t)solver.solve(zero_based_puzzle, out);
}
#endif
