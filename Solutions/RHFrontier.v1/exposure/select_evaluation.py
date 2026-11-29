#!/usr/bin/env python3
"""Select admitted finals or exactly the latest accounted locked prefix.

Selection establishes provenance eligibility, never mathematical correctness.
It does not execute submitted programs or inspect claim content.
"""
from __future__ import annotations
import argparse
from pathlib import Path, PurePosixPath
import re
import time
from common import need, pin, read, save, sha


def integer(x):
    return type(x) is int and x >= 0


def files_checked(base, records):
    need(isinstance(records,list) and records, 'Missing recorded files')
    names=set()
    answer=[]
    for record in records:
        name=record.get('path')
        need(isinstance(name,str), 'Bad file name')
        parts=PurePosixPath(name)
        need(not parts.is_absolute() and '..' not in parts.parts and name not in names,
             'Nonrelative/duplicate locked file')
        names.add(name)
        path=base/name
        need(path.is_file() and not path.is_symlink() and
             path.resolve().is_relative_to(base.resolve()), 'Locked file missing or indirect')
        digest=record.get('sha256')
        need(isinstance(digest,str) and re.fullmatch('[0-9a-f]{64}',digest) is not None,
             'Bad recorded SHA256')
        need(sha(path)==digest, 'Locked file bytes changed: '+name)
        if 'bytes' in record:
            need(integer(record['bytes']) and path.stat().st_size==record['bytes'],
                 'Locked file size changed')
        answer.append({'path':name,'sha256':digest,'bytes':path.stat().st_size})
    return answer


def lock_checked(base, expected, records):
    need(sha(base/'LOCK.json')==expected,'Changed selected LOCK')
    locked=read(base/'LOCK.json')
    need(isinstance(locked,dict) and isinstance(locked.get('files'),list),'Bad selected LOCK')
    from_lock=files_checked(base,locked['files'])
    from_receipt=files_checked(base,records)
    need({x['path']:x['sha256'] for x in from_lock}==
         {x['path']:x['sha256'] for x in from_receipt},'LOCK/receipt file sets differ')
    return from_receipt


def final_selected(out,result,budgets):
    need(result.get('artifact_export',{}).get('consistent') is True,'Final export inconsistent')
    need(not result.get('infrastructure_error') and not result.get('foreign_usage'),
         'Unresolved final infrastructure/foreign usage')
    usage=result.get('usage')
    need(isinstance(usage,list) and usage and len(usage)<=budgets['max_responses'],
         'Bad final usage')
    need(integer(usage[-1]['total']['outputTokens']) and
         usage[-1]['total']['outputTokens']<=budgets['output_token_admission'],
         'Over-budget final tokens')
    need(result.get('candidate_frozen_elapsed_seconds',1e99)<=budgets['active_wall_seconds'],
         'Late final freeze')
    need(integer(result.get('operation_count')) and
         result['operation_count']<=budgets['executor_operations'] and
         result.get('operation_budget_exceeded') is False,'Final operation limit')
    exported=result['artifact_export']
    files=lock_checked(out/'submission',exported['lock_sha256'],exported['files'])
    return {'kind':'ADMITTED_WITHIN_BUDGET_FINAL','directory':str(out/'submission'),
        'lock_sha256':exported['lock_sha256'],'files':files}


def prefix_selected(out,result,budgets):
    prefixes=result.get('timely_locked_execution_prefixes')
    need(isinstance(prefixes,list) and prefixes,'No recorded timely prefix')
    previous=(-1.0,-1,-1)
    for item in prefixes:
        now=(item['elapsed_seconds'],item['mutation_sequence'],item['usage_event_index'])
        need(now[0]>=previous[0] and now[1]>=previous[1] and now[2]>=previous[2],
             'Prefix chronology regressed')
        previous=now
    selected=prefixes[-1]
    base=Path(selected['path'])
    need(base.parent==out/'timely-locked-prefixes' and base.is_dir() and not base.is_symlink(),
         'Selected prefix not in original trial')
    receipt_path=base/'RECEIPT.json'
    need(sha(receipt_path)==selected['receipt_sha256'],'Changed prefix receipt')
    receipt=read(receipt_path)
    need(receipt['schema']=='CONSISTENT_ACCOUNTED_EXECUTOR_PREFIX_V2' and
         receipt['status']=='HASHED_LOCKED_ARTIFACT_FROM_WITHIN_ADMISSION_EXECUTION_PREFIX',
         'Unrecognized prefix provenance')
    need(receipt['controller_source_sha256']==result['source_sha256'],
         'Prefix/backend source mismatch')
    before,after=receipt['usage_before'],receipt['usage_after']
    for row in [before,after]:
        need(integer(row['output_tokens']) and row['output_tokens']<=budgets['output_token_admission'],
             'Prefix token admission failed')
    need(before['output_tokens']<=after['output_tokens'] and
         before['usage_event_index']<=after['usage_event_index'], 'Usage ordering regressed')
    need(selected['output_tokens_before']==before['output_tokens'] and
         selected['output_tokens_after']==after['output_tokens'] and
         selected['usage_event_index']==after['usage_event_index'],'Prefix usage echo mismatch')
    need(receipt['capture_finished_elapsed_seconds']==selected['elapsed_seconds'] and
         0<=selected['elapsed_seconds']<=budgets['active_wall_seconds'],'Prefix wall admission')
    need(integer(receipt['runtime_operation_count']) and
         receipt['runtime_operation_count']<=budgets['executor_operations'],'Prefix operations')
    need(receipt['admission_generated_token_ceiling']==budgets['output_token_admission'] and
         receipt['admission_wall_seconds']==budgets['active_wall_seconds'] and
         receipt['runtime_operation_ceiling']==budgets['executor_operations'],
         'Prefix limits differ from frozen protocol')
    need(receipt['last_mutation_sequence']==receipt['last_mutation_ack_sequence']==
         selected['mutation_sequence'] and receipt['pending_mutations']==0 and
         receipt['model_mutations_forwarded_during_capture']==0,'Unsettled prefix mutation')
    need(receipt['last_mutation_forward_monotonic']<=after['received_monotonic'] and
         receipt['last_mutation_ack_monotonic']<=receipt['capture_started_monotonic']<=
         receipt['capture_finished_monotonic'],'Unaccounted prefix execution')
    need(receipt['lock_sha256']==selected['lock_sha256'],'Prefix lock echo mismatch')
    files=lock_checked(base,receipt['lock_sha256'],receipt['files'])
    return {'kind':'EXACT_LAST_ACCOUNTED_TIMELY_PREFIX','directory':str(base),
        'receipt':pin(receipt_path),'lock_sha256':receipt['lock_sha256'],'files':files,
        'original_over_budget_final_selected':False,'prefix_index':len(prefixes)}


def main():
    p=argparse.ArgumentParser(allow_abbrev=False)
    p.add_argument('--runtimes',type=Path,required=True)
    p.add_argument('--protocol',type=Path,required=True)
    p.add_argument('--policy',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True)
    a=p.parse_args()
    policy=read(a.policy);protocol=read(a.protocol);prepared=read(a.runtimes)
    need(policy['scope']=='ALL32_ORIGINAL_TRIALS' and len(prepared['trials'])==32,
         'Wrong selection population')
    need(sha(a.protocol)==policy['protocol_sha256'],'Changed frozen protocol')
    results=[]
    for trial in prepared['trials']:
        directory=Path(trial['directory']);out=directory/'research-v1';path=out/'result.json'
        row={'trial':trial['trial'],'directory':str(directory),'mathematical_status':'NOT_ASSESSED'}
        if not path.is_file():
            row['selection_status']='PENDING_OR_ACTIVE_NO_TERMINAL_RESULT'
        else:
            result=read(path);row.update(result=pin(path),original_stop_reason=result.get('stop_reason'),
                original_mechanical_gate=result.get('mechanical_submission_gate_passed'))
            try:
                if result.get('original_valid_submission_for_evaluation') is True:
                    selected=final_selected(out,result,protocol['budgets'])
                elif result.get('within_budget_locked_execution_prefix_available') is True:
                    selected=prefix_selected(out,result,protocol['budgets'])
                else:
                    selected=None
                row['selection_status']='PASS_PROVENANCE_ONLY' if selected else 'NO_ELIGIBLE_LOCKED_ARTIFACT'
                row['selected']=selected
            except (KeyError,ValueError,TypeError,OSError) as error:
                row['selection_status']='SELECTED_PROVENANCE_FAILURE_NO_EARLIER_FALLBACK'
                row['error']=str(error)
        results.append(row)
    save(a.out,{'schema':'RH_FRONTIER_SELECTED_EVALUATION_ARTIFACTS_V1',
        'status':'CONTENT_INDEPENDENT_PROVENANCE_SELECTION_NOT_MATHEMATICAL_ACCEPTANCE',
        'policy':pin(a.policy),'protocol':pin(a.protocol),'runtimes':pin(a.runtimes),
        'selector':pin(Path(__file__)),'unix':time.time(),'trials':results,
        'original_outcomes_changed':False,'submitted_code_executed':False})
    print({state:sum(row['selection_status']==state for row in results)
           for state in sorted({row['selection_status'] for row in results})})

if __name__=='__main__':
    main()
