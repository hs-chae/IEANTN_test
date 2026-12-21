# IEANTN 프로그램 검증(PV) 결과: 여기서 시작

[영문 안내](README.md)를 짧게 줄인 한국어 안내입니다.

이 체크아웃은 IEANTN 프로그램 검증 작업의 권장 진입점입니다. 검증된 C 프로그램, 그 Lean 모델과 증명, 그리고 그 결과를 쓰는
IEANTN 결론이 하나의 Lean 트리에 함께 있습니다.

- **저장소:** `hs-chae/IEANTN_test`, 브랜치 `ieantn_consolidation`(2026-12-21 push, 로컬 이름 `consolidation/ieantn-pv-20261221`). 관련 원격 ref는
  [HANDOFF.md](../../HANDOFF.md)에 있습니다.
- **기준 커밋:** 원격 브랜치 `exposure_test` 안의 `a35c1ee8`. 이 커밋은 다음을 합친 트리입니다.
  - 연구 사슬 `research/lcm-source-first-pv-20261112` → … → `research/rh-frontier-prime-gaps-pnt-pv-20261128`
  - `research/qrh-pv-synergy-20261114`의 계산 기록
  - 대안 PV 패키지 포팅
- **이 브랜치의 변경:** 문서, 실행 스크립트 하나, 기록 정리뿐입니다. Lean 명제와 증명은 바꾸지 않았습니다.

## 응용 지도

| 응용 | 먼저 볼 노드 | 프로그램 검증 방식 |
|---|---|---|
| FKS2 상수와 Table 4 | `FKS2Numerics.v2`–`v7` → `FKS2.v4`/`v5`/`v7`/`v9` | C 소스를 Lean 모델에서 실행, 유한 사실은 `native_decide` |
| QRH 모멘트, ψ → θ → π | `MomentPNT.v1`, `QRHCH2`, `QRHPropagation`, `CH2` | C 소스 조각, 커널 검사 질량 계산 |
| LCM과 PrimeCover | `Lcm.v1`–`v6`, `LCMSourcePV.v1` | `Lcm.v1`의 native 단계를 C 소스 실행 증명으로 대체 |
| Ramanujan 프로그램 합성 | `RamanujanNumerics`, `RamanujanGap`, `RamanujanSourcePV.v1` | 프로그램 A → π 구간 → 프로그램 B |
| 명시적 PNT와 소수 간격 | `RHPrimeCounting`, `PrimeInterval`, `RHFrontier.v1` | 소스 우선 PV, 대부분 RH 가정 |
| Goldbach C/CUDA | `GoldbachCountNumerics.v1` | 여기서는 `numerical`이고, Lean 증명은 `hs-chae/goldbach_pv`에 있음 |

자세한 내용은 [COVERAGE.md](COVERAGE.md)에 있습니다. 행마다 계산이 어디에 표현되는지, 무엇을 검사했는지, 무엇을 가정하는지를 답합니다.

## 어떤 판을 쓰나

- **V1(이 브랜치):** 네트워크 전체를 읽거나 확장할 때.
- **V2 `qrh-2pv_B`:** native-assisted 증거 기록과 PVCore 설계를 볼 때. 새 체크아웃에서는 검사기의 빌드 대상 하나를 고친 로컬 브랜치
  `consolidation/qrh-2pv_B-20261221`을 쓴다.
- **V3 `goldbach_pv`:** GPU 바이너리 검증을 볼 때.
- **V4 `binary`:** AArch64 바이너리 검증을 볼 때.

[VARIANTS.md](VARIANTS.md)에 커밋, 원격 상태, 빠른 시작, 비교가 있습니다.

## 빠른 시작

```sh
bash scripts/pv_quickstart.sh
```

스크립트는 다음을 차례로 합니다.

1. Mathlib 캐시를 받는다.
2. 코어를 빌드한다.
3. 예제 `Solutions/FKS2Numerics.v5`를 빌드한다.
4. 빌드 기록을 다시 만들어 커밋된 것과 비교한다.
5. 저장소 `check`를 실행한다.

새 클론에서 779초(약 13분) 걸렸습니다. Mathlib 파일이 이미 `~/.cache/mathlib`에 있던 경우입니다. 디스크는 체크아웃에 약 21 GB,
Mathlib 캐시에 8 GB가 듭니다. 필요한 것은 git, elan, `pyyaml`이 있는 Python 3이고 GPU는 필요 없습니다. 측정 시간과 결과는
[VERIFICATION.md](VERIFICATION.md)에 있습니다.

## 예제: C 프로그램에서 π 상한까지

1. `Solutions/FKS2Numerics.v5/c/fks2_table4_transport.c` (30칸 binary64 표와 `sum.c` 본문)
2. Lean 모델 안에서 실행한다(`FKS2Table4.numerical_pi`).
3. `FKS2Numerics.v5.challenge_numerical_pi`: 가정은 `QRHCH2.v5.psi_refined_bound`와 `FKS2.v6.table4_anchor_300`이고,
   결론은 x ≥ e³³⁰에서 E_π(x) ≤ 5·10⁻¹⁶이다.
4. `FKS2.v7.challenge_absolute_pi_bound`가 이 결론을 사용한다.

공리는 표준 공리 3개와 native 사실 7개(`native_decide`)입니다. Comparator 영수증은 없습니다.

C 소스의 상수 하나를 바꾸면 고정된 sha256이 맞지 않습니다. 그러면 `check`가 계산 기록을 낡았다고 보고하고 `build-record`도
실패합니다.

## 알려진 공백

- **`check`가 두 부분에서 실패한다.** 둘 다 물려받은 것입니다.
  - upstream을 가리키는 영수증 49건
  - `reason` 필드가 없는 결론 384건(노드 버전 102개). `reason`은 빌드 기록에서 와야 하므로 이 브랜치는 하나도 넣지 않았습니다.
    - 219건은 저자가 커밋한 `#print axioms` 출력에 표준 공리만 나옵니다.
    - 165건은 기록이 없습니다.
    - 목록은 `python3 scripts/pv_reason_evidence.py`로 볼 수 있습니다.
    - 하나씩 닫으려면 `python3 scripts/ieantn.py build-record <노드> --conclusion <결론>`을 실행합니다.
- **upstream과의 거리:** 포크 기준점 `ef21db9b` 이후 upstream 커밋이 779개 있습니다. 병합은 하지 않았습니다.
- **무거운 재현:** LCM, Ramanujan, RH 패키지는 각자의 봉인된 소스 재현(수 시간)이 있습니다. 명령은 각 패키지 README에
  있습니다.
- **모델 검증과 물리 실행은 다르다:** H100 같은 장치에서의 실행은 시험으로만 뒷받침됩니다.
