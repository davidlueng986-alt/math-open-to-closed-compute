#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

using Integer = std::uint64_t;
using WideInteger = __uint128_t;

struct OrbitState {
    Integer difference;
    Integer height;
};

OrbitState step(OrbitState state, Integer modulus) {
    auto square = [modulus](Integer x) -> Integer {
        return static_cast<Integer>(static_cast<WideInteger>(x) * x % modulus);
    };
    const Integer nextHeight = square(state.height);
    const Integer nextDifference =
        (2 * square(state.difference) + modulus - nextHeight) % modulus;
    return {nextDifference, nextHeight};
}

int main() {
    constexpr Integer limit = 1'000'000'000;
    std::vector<bool> composite(limit / 2 + 1);
    for (Integer p = 3; p * p <= limit; p += 2) {
        if (composite[p / 2]) continue;
        for (Integer m = p * p; m <= limit; m += 2 * p) {
            composite[m / 2] = true;
        }
    }
    Integer candidates = 0;
    Integer divisors = 0;
    Integer repeated = 0;
    Integer largestLevel = 0;
    for (Integer p = 7; p <= limit; p += (p % 8 == 7 ? 2 : 6)) {
        if (composite[p / 2]) continue;
        ++candidates;
        const Integer groupOrder = p % 8 == 1 ? p - 1 : p + 1;
        const Integer bound = std::countr_zero(groupOrder) - 2;
        OrbitState state{p - 1, 3};
        for (Integer j = 1; j <= bound; ++j) {
            state = step(state, p);
            if (state.difference != 0) continue;
            ++divisors;
            if (j > largestLevel) largestLevel = j;
            const Integer modulus = p * p;
            OrbitState lifted{modulus - 1, 3};
            for (Integer k = 0; k < j; ++k) {
                lifted = step(lifted, modulus);
            }
            if (lifted.difference == 0) {
                ++repeated;
                std::cout << "repeat " << p << " at level " << j << '\n';
            }
            break;
        }
    }
    std::cout << "limit=" << limit << " candidate_primes=" << candidates
              << " divisors=" << divisors << " repeated=" << repeated
              << " largest_level_hit=" << largestLevel << '\n';
}
