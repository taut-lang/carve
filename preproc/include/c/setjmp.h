#ifndef _CARVE_SETJMP_H
#define _CARVE_SETJMP_H
typedef long long jmp_buf[32];
#ifdef _WIN32
int _setjmp(jmp_buf env, void *frame);
#define setjmp(env) _setjmp((env), (void *)0)
#else
int setjmp(jmp_buf env);
#endif
void longjmp(jmp_buf env, int val);
#endif
