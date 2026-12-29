"""Run from the repository root with python3 verify/run_all.py."""
import sys
from time import perf_counter
import traceback

if __package__:
    from . import word_ramsey, tree_quantifiers, omega_chain, omega_ramsey
else:
    import word_ramsey, tree_quantifiers, omega_chain, omega_ramsey


def main():
    start = perf_counter()
    passed = failures = 0
    for name,run in (
        ('1 word Ramsey',word_ramsey.run),
        ('2 tree Inf and Ramsey',tree_quantifiers.run),
        ('3 omega chain',omega_chain.run),
        ('4 counter gadget',tree_quantifiers.run_gadget),
        ('5 omega Ramsey undec & non-inj word',omega_ramsey.run),
    ):
        print(f'Suite {name}',flush=True)
        then = perf_counter()
        try:
            count,stats = run()
            if not stats[True] or not stats[False]:
                raise AssertionError(f'one-sided coverage {stats}')
        except Exception:
            failures += 1
            traceback.print_exc()
            print(f'FAIL {name} after {perf_counter()-then:.3f}s',flush=True)
        else:
            passed += sum(stats.values())
            print(f'PASS {count} automata/instances, {sum(stats.values())} checks, '
                  f'True={stats[True]} False={stats[False]} in {perf_counter()-then:.3f}s',flush=True)
    print(f'{passed} checks in passing suites, {failures} failed suites, '
          f'{perf_counter()-start:.3f}s total')
    return int(bool(failures))


if __name__=='__main__':
    sys.exit(main())
